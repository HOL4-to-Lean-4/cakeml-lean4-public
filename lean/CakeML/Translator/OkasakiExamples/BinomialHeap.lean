-- Translation of CakeML `translator/okasaki-examples/BinomialHeapScript.sml` (milestone 7).
import CakeML.Translator.OkasakiExamples.OkasakiMisc
import CakeML.Prelude.BagExtra
import CakeML.Basis.ListProg
import CakeML.Aux.M7PartD.Pairs

noncomputable section
open Classical
namespace BinomialHeap
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}

/- HOL4: Datatype:
  tree = Node num 'a (tree list) -/
inductive tree (α : Type) where
  | Node : (Nat) → α → (List (tree α)) → tree α
instance {α : Type} [Nonempty α] : Nonempty (tree α) := ⟨.Node Classical.ofNonempty Classical.ofNonempty []⟩
export tree (Node)
/- HOL4: ∀a0 a1 a2 f. tree_CASE (Node a0 a1 a2) f = f a0 a1 a2 -/
def tree_CASE {α ρ : Type} : tree α → ((Nat) → α → (List (tree α)) → ρ) → ρ
  | .Node a0 a1 a2, f => f a0 a1 a2

mutual
/- HOL4: ∀f0 a0 a1 a2. tree_size f0 (Node a0 a1 a2) = 1 + a0 + f0 a1 + list_size (tree_size f0) a2 -/
def tree_size (f0 : α → Nat) : tree α → Nat
  | .Node a0 a1 a2 => 1 + a0 + f0 a1 + Aux.tree_list_size f0 a2
/- HOL4: list_size (tree_size f0) (the instance used above) -/
def Aux.tree_list_size (f0 : α → Nat) : List (tree α) → Nat
  | [] => 0
  | x :: xs => 1 + (tree_size f0 x + Aux.tree_list_size f0 xs)
end

mutual
/- HOL4: treeMAP f (Node a0 a1 a2) = Node a0 (f a1) (MAP (treeMAP f) a2) -/
def treeMAP (f : α → β) : tree α → tree β
  | .Node a0 a1 a2 => .Node a0 (f a1) (Aux.treeMAP_list f a2)
/- HOL4: MAP (treeMAP f) (the instance used above) -/
def Aux.treeMAP_list (f : α → β) : List (tree α) → List (tree β)
  | [] => []
  | x :: xs => treeMAP f x :: Aux.treeMAP_list f xs
end

mutual
/- HOL4: treeSET (Node a0 a1 a2) = a1 INSERT BIGUNION (IMAGE treeSET (set a2)) -/
def treeSET : tree α → set α
  | .Node _ a1 a2 => INSERT a1 (Aux.treeSET_list a2)
/- HOL4: \l. BIGUNION (IMAGE treeSET (set l)) (the instance used above) -/
def Aux.treeSET_list : List (tree α) → set α
  | [] => EMPTY
  | x :: xs => UNION (treeSET x) (Aux.treeSET_list xs)
end

/- HOL4: treeREL = (λR x y. ∃z. (∀p. p ∈ treeSET z ⇒ R (FST p) (SND p)) ∧ treeMAP FST z = x ∧ treeMAP SND z = y) -/
def treeREL (R : α → β → Prop) (x : tree α) (y : tree β) : Prop :=
  ∃ z : tree (α × β), (∀ p, p ∈ treeSET z → R p.1 p.2) ∧ treeMAP Prod.fst z = x ∧ treeMAP Prod.snd z = y

theorem Aux.treeMAP_list_eq (f : α → β) : ∀ l, Aux.treeMAP_list f l = MAP (treeMAP f) l
  | [] => by simp [Aux.treeMAP_list, MAP]
  | x :: xs => by simp [Aux.treeMAP_list, MAP, Aux.treeMAP_list_eq f xs]
/- HOL4: ∀f af. treeMAP f (tree_CONS af) = tree_CONS ((I ## f ## MAP (treeMAP f)) af) -/
/- HOL4: ∀af.
    treeSET (tree_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (BIMG (K ∅) ∘ set) ∘ setSND)) ∘ setSND)
      af ∪
    BIGUNION
      (IMAGE treeSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setFST)
            (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setSND) af)) -/
structure Aux.treeLayer where
  pack : {α : Type} → Nat × α × List (tree α) → tree α
  natural : ∀ {α β : Type} (f : α → β) (x : Nat × α × List (tree α)),
    treeMAP f (pack x) = pack (x.1, f x.2.1, MAP (treeMAP f) x.2.2)
  support : ∀ {α : Type} (x : Nat × α × List (tree α)),
    treeSET (pack x) = INSERT x.2.1 (Aux.treeSET_list x.2.2)
def Aux.tree_layer : Aux.treeLayer :=
  Classical.choice ⟨⟨fun x => .Node x.1 x.2.1 x.2.2, by
    intro α β f x; simp [treeMAP, Aux.treeMAP_list_eq], by intro α x; simp [treeSET]⟩⟩
/- HOL4: tree_CONS (characterised by the equations for treeMAP and treeSET above) -/
def tree_CONS : Nat × α × List (tree α) → tree α := Aux.tree_layer.pack

/- HOL4: Type heap = ``:'a tree list`` -/
abbrev heap (α : Type) : Type := List (tree α)

mutual
/- HOL4: heap_to_bag [] = {||} ∧ (∀hs h. heap_to_bag (h::hs) = tree_to_bag h ⊎ heap_to_bag hs) ∧
  ∀x v0 hs. tree_to_bag (Node v0 x hs) = BAG_INSERT x (heap_to_bag hs) -/
def heap_to_bag : List (tree α) → bag α
  | [] => EMPTY_BAG
  | h :: hs => BAG_UNION (tree_to_bag h) (heap_to_bag hs)
/- HOL4: heap_to_bag [] = {||} ∧ (∀hs h. heap_to_bag (h::hs) = tree_to_bag h ⊎ heap_to_bag hs) ∧
  ∀x v0 hs. tree_to_bag (Node v0 x hs) = BAG_INSERT x (heap_to_bag hs) -/
def tree_to_bag : tree α → bag α
  | .Node v0 x hs => BAG_INSERT x (heap_to_bag hs)
end
mutual
/- HOL4: (∀leq get_key. is_heap_ordered get_key leq [] ⇔ T) ∧
  (∀ts t leq get_key.
     is_heap_ordered get_key leq (t::ts) ⇔ is_heap_ordered_tree get_key leq t ∧ is_heap_ordered get_key leq ts) ∧
  ∀x v0 leq hs get_key.
    is_heap_ordered_tree get_key leq (Node v0 x hs) ⇔
    is_heap_ordered get_key leq hs ∧ BAG_EVERY (λy. leq (get_key x) (get_key y)) (heap_to_bag hs) -/
def is_heap_ordered (get_key : α → β) (leq : β → β → Prop) : List (tree α) → Prop
  | [] => True
  | t :: ts => (is_heap_ordered_tree get_key leq t) ∧ (is_heap_ordered get_key leq ts)
/- HOL4: (∀leq get_key. is_heap_ordered get_key leq [] ⇔ T) ∧
  (∀ts t leq get_key.
     is_heap_ordered get_key leq (t::ts) ⇔ is_heap_ordered_tree get_key leq t ∧ is_heap_ordered get_key leq ts) ∧
  ∀x v0 leq hs get_key.
    is_heap_ordered_tree get_key leq (Node v0 x hs) ⇔
    is_heap_ordered get_key leq hs ∧ BAG_EVERY (λy. leq (get_key x) (get_key y)) (heap_to_bag hs) -/
def is_heap_ordered_tree (get_key : α → β) (leq : β → β → Prop) : tree α → Prop
  | .Node v0 x hs => (is_heap_ordered get_key leq hs) ∧ (BAG_EVERY (fun y => leq (get_key x) (get_key y)) (heap_to_bag hs))
end
/- HOL4: empty = [] -/
def empty : List α :=
  []
/- HOL4: (is_empty [] ⇔ T) ∧ (is_empty (v::v1) ⇔ F) -/
def is_empty : List α → Prop
  | [] => True
  | v :: v1 => False
/- HOL4: ∀r x c. rank (Node r x c) = r -/
def rank : tree α → Nat
  | .Node r x c => r
/- HOL4: ∀r x c. root (Node r x c) = x -/
def root : tree α → α
  | .Node r x c => x
/- HOL4: link get_key leq (Node r x1 c1) (Node r' x2 c2) =
  if leq (get_key x1) (get_key x2) then Node (r + 1) x1 (Node r' x2 c2::c1) else Node (r + 1) x2 (Node r x1 c1::c2) -/
def link (get_key : α → β) (leq : β → β → Prop) : tree α → tree α → tree α
  | .Node r x1 c1, .Node r' x2 c2 => if leq (get_key x1) (get_key x2) then Node (r + 1) x1 ((Node r' x2 c2) :: c1) else Node (r + 1) x2 ((Node r x1 c1) :: c2)
/- HOL4: (∀get_key leq t. ins_tree get_key leq t [] = [t]) ∧
  ∀get_key leq t t' ts'.
    ins_tree get_key leq t (t'::ts') =
    if rank t < rank t' then t::t'::ts' else ins_tree get_key leq (link get_key leq t t') ts' -/
def ins_tree (get_key : α → β) (leq : β → β → Prop) : tree α → List (tree α) → List (tree α)
  | t, [] => [t]
  | t, t' :: ts' => if (rank t) < (rank t') then t :: (t' :: ts') else ins_tree get_key leq (link get_key leq t t') ts'
/- HOL4: ∀get_key leq x ts. insert get_key leq x ts = ins_tree get_key leq (Node 0 x []) ts -/
def insert (get_key : α → β) (leq : β → β → Prop) (x : α) (ts : List (tree α)) : List (tree α) :=
  ins_tree get_key leq (Node 0 x []) ts
/- HOL4: (∀ts leq get_key. merge get_key leq ts [] = ts) ∧ (∀v7 v6 leq get_key. merge get_key leq [] (v6::v7) = v6::v7) ∧
  ∀ts2 ts1 t2 t1 leq get_key.
    merge get_key leq (t1::ts1) (t2::ts2) =
    if rank t1 < rank t2 then t1::merge get_key leq ts1 (t2::ts2)
    else if rank t2 < rank t1 then t2::merge get_key leq (t1::ts1) ts2
    else ins_tree get_key leq (link get_key leq t1 t2) (merge get_key leq ts1 ts2) -/
def merge (get_key : α → β) (leq : β → β → Prop) : List (tree α) → List (tree α) → List (tree α)
  | ts, [] => ts
  | [], v6 :: v7 => v6 :: v7
  | t1 :: ts1, t2 :: ts2 => if (rank t1) < (rank t2) then t1 :: (merge get_key leq ts1 (t2 :: ts2)) else if (rank t2) < (rank t1) then t2 :: (merge get_key leq (t1 :: ts1) ts2) else ins_tree get_key leq (link get_key leq t1 t2) (merge get_key leq ts1 ts2)
private structure remove_min_tree_outside (α β : Type) where
  fn : (α → β) → (β → β → Prop) → tree α × List (tree α)
/-- values of `remove_min_tree` at the arguments for which HOL4 saves no equation -/
private def remove_min_tree_out {α β : Type}[Nonempty α] : remove_min_tree_outside α β := Classical.choice ⟨⟨fun _ _ => Classical.ofNonempty⟩⟩
/- HOL4: (∀t leq get_key. remove_min_tree get_key leq [t] = (t,[])) ∧
  ∀v9 v8 t leq get_key.
    remove_min_tree get_key leq (t::v8::v9) =
    (let
       (t',ts') = remove_min_tree get_key leq (v8::v9)
     in
       if leq (get_key (root t)) (get_key (root t')) then (t,v8::v9) else (t',t::ts')) -/
def remove_min_tree [Nonempty α] (get_key : α → β) (leq : β → β → Prop) : List (tree α) → tree α × List (tree α)
  | [t] => (t, [])
  | t :: (v8 :: v9) => let (t', ts') := remove_min_tree get_key leq (v8 :: v9); if leq (get_key (root t)) (get_key (root t')) then (t, v8 :: v9) else (t', t :: ts')
  | [] => remove_min_tree_out.fn get_key leq
/- HOL4: ∀get_key leq ts. find_min get_key leq ts = (let (t,ts') = remove_min_tree get_key leq ts in root t) -/
def find_min[Nonempty α] (get_key : α → β) (leq : β → β → Prop) (ts : List (tree α)) : α :=
  let (t, ts') := remove_min_tree get_key leq ts; root t
/- HOL4: ∀get_key leq ts.
    delete_min get_key leq ts =
    case remove_min_tree get_key leq ts of (Node v2 x ts1,ts2) => merge get_key leq (REVERSE ts1) ts2 -/
def delete_min[Nonempty α] (get_key : α → β) (leq : β → β → Prop) (ts : List (tree α)) : List (tree α) :=
  match remove_min_tree get_key leq ts with | (.Node v2 x ts1, ts2) => merge get_key leq (REVERSE ts1) ts2 
mutual
/- HOL4: heap_size [] = 0 ∧ (∀ts t. heap_size (t::ts) = heap_tree_size t + heap_size ts) ∧
  ∀v1 v0 trees. heap_tree_size (Node v0 v1 trees) = 1 + heap_size trees -/
def heap_size : List (tree α) → Nat
  | [] => 0
  | t :: ts => (heap_tree_size t) + (heap_size ts)
/- HOL4: heap_size [] = 0 ∧ (∀ts t. heap_size (t::ts) = heap_tree_size t + heap_size ts) ∧
  ∀v1 v0 trees. heap_tree_size (Node v0 v1 trees) = 1 + heap_size trees -/
def heap_tree_size : tree α → Nat
  | .Node v0 v1 trees => 1 + (heap_size trees)
end
/- HOL4: (∀x r. is_binomial_tree (Node r x []) ⇔ r = 0) ∧
  ∀x ts t r.
    is_binomial_tree (Node r x (t::ts)) ⇔
    SORTED $> (MAP rank (t::ts)) ∧ r ≠ 0 ∧ is_binomial_tree t ∧ rank t = r − 1 ∧ is_binomial_tree (Node (r − 1) x ts) -/
def is_binomial_tree : tree α → Prop
  | .Node r x [] => r = 0
  | .Node r x (t :: ts) => (SORTED (fun x y : Nat => x > y) (MAP rank (t :: ts))) ∧ ((r ≠ 0) ∧ ((is_binomial_tree t) ∧ (((rank t) = (r - 1)) ∧ (is_binomial_tree (Node (r - 1) x ts)))))
termination_by t => sizeOf t
/- HOL4: ∀h. is_binomial_heap h ⇔ EVERY is_binomial_tree h ∧ SORTED $< (MAP rank h) -/
def is_binomial_heap (h : List (tree α)) : Prop :=
  (EVERY is_binomial_tree h) ∧ (SORTED (fun x y : Nat => x < y) (MAP rank h))

/- HOL4: ∀a0 a1 a2.
    remove_min_tree_side a0 a1 a2 ⇔
    ((∃x1_t_. a2 = [x1_t_]) ∨ ∃x4_v9_ x3_v8_ x2_t_. a2 = x2_t_::x3_v8_::x4_v9_) ∧
    ∀x8_v7_ x7_v6_.
      (a2 = [] ⇒ F) ∧
      (a2 = x8_v7_::x7_v6_ ⇒ ∀x6_v5_ x5_v4_. x7_v6_ = x6_v5_::x5_v4_ ⇒ T ∧ remove_min_tree_side a0 a1 (x6_v5_::x5_v4_)) -/
def remove_min_tree_side : (α → β) → (β → β → Prop) → List (tree α) → Prop
  | _, _, [] => False
  | _, _, [_] => True
  | f, r, _ :: x :: xs => True ∧ remove_min_tree_side f r (x :: xs)
/- HOL4: ∀v4 v5 v6. find_min_side v4 v5 v6 ⇔ remove_min_tree_side v4 v5 v6 -/
def find_min_side (v4 : α → β) (v5 : β → β → Prop) (v6 : List (tree α)) : Prop :=
  remove_min_tree_side v4 v5 v6
/- HOL4: ∀v6 v7 v8. delete_min_side v6 v7 v8 ⇔ remove_min_tree_side v6 v7 v8 -/
def delete_min_side (v6 : α → β) (v7 : β → β → Prop) (v8 : List (tree α)) : Prop :=
  remove_min_tree_side v6 v7 v8

mutual
/- HOL4: (∀t_'a_v n l a.
     BINOMIALHEAP_TREE_v t_'a_v (Node n a l) =
     Conv (SOME (TypeStamp «Node» 6 0)) [NUM_v n; t_'a_v a; BINOMIALHEAP_TREE_v_aux_1 t_'a_v l]) ∧
  (∀t_'a_v. BINOMIALHEAP_TREE_v_aux_1 t_'a_v [] = Conv (SOME (TypeStamp «[]» 1 0)) []) ∧
  ∀t_'a_v t h.
    BINOMIALHEAP_TREE_v_aux_1 t_'a_v (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [BINOMIALHEAP_TREE_v t_'a_v h; BINOMIALHEAP_TREE_v_aux_1 t_'a_v t] -/
def BINOMIALHEAP_TREE_v (t_'a_v : α → v) : tree α → v
  | .Node n a l => Conv (some (TypeStamp (mlit "Node") 6 0)) [NUM_v n, t_'a_v a, BINOMIALHEAP_TREE_v_aux_1 t_'a_v l]
/- HOL4: (∀t_'a_v n l a.
     BINOMIALHEAP_TREE_v t_'a_v (Node n a l) =
     Conv (SOME (TypeStamp «Node» 6 0)) [NUM_v n; t_'a_v a; BINOMIALHEAP_TREE_v_aux_1 t_'a_v l]) ∧
  (∀t_'a_v. BINOMIALHEAP_TREE_v_aux_1 t_'a_v [] = Conv (SOME (TypeStamp «[]» 1 0)) []) ∧
  ∀t_'a_v t h.
    BINOMIALHEAP_TREE_v_aux_1 t_'a_v (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [BINOMIALHEAP_TREE_v t_'a_v h; BINOMIALHEAP_TREE_v_aux_1 t_'a_v t] -/
def BINOMIALHEAP_TREE_v_aux_1 (t_'a_v : α → v) : List (tree α) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | h :: t => Conv (some (TypeStamp (mlit "::") 1 1)) [BINOMIALHEAP_TREE_v t_'a_v h, BINOMIALHEAP_TREE_v_aux_1 t_'a_v t]
end
mutual
/- HOL4: ∀x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ a v.
    BINOMIALHEAP_TREE_TYPE a (Node x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Node» 6 0)) [v1_1; v1_2; v1_3] ∧ NUM x_3_x1_1_ v1_1 ∧ a x_2_x1_2_ v1_2 ∧
      LIST_TYPE (BINOMIALHEAP_TREE_TYPE a) x_1_x1_3_ v1_3 -/
def BINOMIALHEAP_TREE_TYPE (a : α → v → Prop) : tree α → v → Prop
  | .Node x_3_x1_1_ x_2_x1_2_ x_1_x1_3_, v => ∃ v1_1 v1_2 v1_3, (v = (Conv (some (TypeStamp (mlit "Node") 6 0)) [v1_1, v1_2, v1_3])) ∧ ((NUM x_3_x1_1_ v1_1) ∧ ((a x_2_x1_2_ v1_2) ∧ (Aux.BINOMIALHEAP_TREE_TYPE_list a x_1_x1_3_ v1_3)))
/- HOL4: LIST_TYPE (BINOMIALHEAP_TREE_TYPE a) (the instance used above) -/
def Aux.BINOMIALHEAP_TREE_TYPE_list (a : α → v → Prop) : List (tree α) → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y, z] ∧ BINOMIALHEAP_TREE_TYPE a x y ∧ Aux.BINOMIALHEAP_TREE_TYPE_list a xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
end
/- HOL4: empty_v, specified by the saved theorem LIST_TYPE a empty empty_v (which determines it) -/
def empty_v : v := LIST_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: BinomialHeap_env = write «empty» empty_v ListProg_env_81 -/
def BinomialHeap_env : sem_env v :=
  write (mlit "empty") empty_v ListProg_env_81
/- HOL4: is_empty_v =
  Closure (merge_env BinomialHeap_env init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def is_empty_v : v :=
  Closure (merge_env BinomialHeap_env init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: BinomialHeap_env_0 = write «is_empty» is_empty_v BinomialHeap_env -/
def BinomialHeap_env_0 : sem_env v :=
  write (mlit "is_empty") is_empty_v BinomialHeap_env
/- HOL4: BinomialHeap_env_1 = write_cons «Node» (3,TypeStamp «Node» 6 0) BinomialHeap_env_0 -/
def BinomialHeap_env_1 : sem_env v :=
  write_cons (mlit "Node") (3, TypeStamp (mlit "Node") 6 0) BinomialHeap_env_0
/- HOL4: rank_v =
  Closure (merge_env BinomialHeap_env_1 init_env) «v4»
    (Mat (Var (Short «v4»)) [(Pcon (SOME (Short «Node»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def rank_v : v :=
  Closure (merge_env BinomialHeap_env_1 init_env) (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Node"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v3")))])
/- HOL4: BinomialHeap_env_2 = write «rank» rank_v BinomialHeap_env_1 -/
def BinomialHeap_env_2 : sem_env v :=
  write (mlit "rank") rank_v BinomialHeap_env_1
/- HOL4: root_v =
  Closure (merge_env BinomialHeap_env_2 init_env) «v4»
    (Mat (Var (Short «v4»)) [(Pcon (SOME (Short «Node»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def root_v : v :=
  Closure (merge_env BinomialHeap_env_2 init_env) (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "Node"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v2")))])
/- HOL4: BinomialHeap_env_3 = write «root» root_v BinomialHeap_env_2 -/
def BinomialHeap_env_3 : sem_env v :=
  write (mlit "root") root_v BinomialHeap_env_2
/- HOL4: link_v =
  Closure (merge_env BinomialHeap_env_3 init_env) «v8»
    (Fun «v9»
       (Fun «v7»
          (Fun «v10»
             (Mat (Var (Short «v7»))
                [(Pcon (SOME (Short «Node»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                  Mat (Var (Short «v10»))
                    [(Pcon (SOME (Short «Node»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                      If
                        (App Opapp
                           [App Opapp [Var (Short «v9»); App Opapp [Var (Short «v8»); Var (Short «v5»)]];
                            App Opapp [Var (Short «v8»); Var (Short «v2»)]])
                        (Con (SOME (Short «Node»))
                           [App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)]; Var (Short «v5»);
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «Node»)) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)];
                               Var (Short «v4»)]])
                        (Con (SOME (Short «Node»))
                           [App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)]; Var (Short «v2»);
                            Con (SOME (Short «::»))
                              [Con (SOME (Short «Node»)) [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»)];
                               Var (Short «v1»)]]))])])))) -/
def link_v : v :=
  Closure (merge_env BinomialHeap_env_3 init_env) (mlit "v8") (ast.Fun (mlit "v9") (ast.Fun (mlit "v7") (ast.Fun (mlit "v10") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "Node"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v10"))) [(ast.Pcon (some (Short (mlit "Node"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v9")), ast.App ast.Opapp [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v5"))]], ast.App ast.Opapp [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v2"))]]) (ast.Con (some (Short (mlit "Node"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v6")), ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Node"))) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))]]) (ast.Con (some (Short (mlit "Node"))) [ast.App (ast.Arith ast.Add ast.IntT) [ast.Var (Short (mlit "v6")), ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "::"))) [ast.Con (some (Short (mlit "Node"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))]]))])]))))
/- HOL4: BinomialHeap_env_4 = write «link» link_v BinomialHeap_env_3 -/
def BinomialHeap_env_4 : sem_env v :=
  write (mlit "link") link_v BinomialHeap_env_3
/- HOL4: ins_tree_v =
  Recclosure (merge_env BinomialHeap_env_4 init_env)
    [(«ins_tree»,«v3»,
      Fun «v4»
        (Fun «v6»
           (Fun «v5»
              (Mat (Var (Short «v5»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   If
                     (App (Test (Compare Lt) IntT)
                        [App Opapp [Var (Short «rank»); Var (Short «v6»)];
                         App Opapp [Var (Short «rank»); Var (Short «v2»)]])
                     (Con (SOME (Short «::»))
                        [Var (Short «v6»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «ins_tree»); Var (Short «v3»)]; Var (Short «v4»)];
                            App Opapp
                              [App Opapp
                                 [App Opapp [App Opapp [Var (Short «link»); Var (Short «v3»)]; Var (Short «v4»)];
                                  Var (Short «v6»)]; Var (Short «v2»)]]; Var (Short «v1»)]))]))))] «ins_tree» -/
def ins_tree_v : v :=
  Recclosure (merge_env BinomialHeap_env_4 init_env) [((mlit "ins_tree"), (mlit "v3"), ast.Fun (mlit "v4") (ast.Fun (mlit "v6") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "rank")), ast.Var (Short (mlit "v6"))], ast.App ast.Opapp [ast.Var (Short (mlit "rank")), ast.Var (Short (mlit "v2"))]]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "ins_tree")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v1"))]))]))))] (mlit "ins_tree")
/- HOL4: BinomialHeap_env_5 = write «ins_tree» ins_tree_v BinomialHeap_env_4 -/
def BinomialHeap_env_5 : sem_env v :=
  write (mlit "ins_tree") ins_tree_v BinomialHeap_env_4
/- HOL4: insert_v =
  Closure (merge_env BinomialHeap_env_5 init_env) «v1»
    (Fun «v2»
       (Fun «v4»
          (Fun «v3»
             (App Opapp
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «ins_tree»); Var (Short «v1»)]; Var (Short «v2»)];
                    Con (SOME (Short «Node»)) [Lit (IntLit 0); Var (Short «v4»); Con (SOME (Short «[]»)) []]];
                 Var (Short «v3»)])))) -/
def insert_v : v :=
  Closure (merge_env BinomialHeap_env_5 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v4") (ast.Fun (mlit "v3") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "ins_tree")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "Node"))) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "[]"))) []]], ast.Var (Short (mlit "v3"))]))))
/- HOL4: BinomialHeap_env_6 = write «insert» insert_v BinomialHeap_env_5 -/
def BinomialHeap_env_6 : sem_env v :=
  write (mlit "insert") insert_v BinomialHeap_env_5
/- HOL4: merge_v =
  Recclosure (merge_env BinomialHeap_env_6 init_env)
    [(«merge»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Fun «v8»
              (Mat (Var (Short «v8»))
                 [(Pcon (SOME (Short «[]»)) [],Var (Short «v7»));
                  (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                   Mat (Var (Short «v7»))
                     [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                       If
                         (App (Test (Compare Lt) IntT)
                            [App Opapp [Var (Short «rank»); Var (Short «v2»)];
                             App Opapp [Var (Short «rank»); Var (Short «v4»)]])
                         (Con (SOME (Short «::»))
                            [Var (Short «v2»);
                             App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v5»)]; Var (Short «v6»)];
                                   Var (Short «v1»)]; Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]]])
                         (If
                            (App (Test (Compare Lt) IntT)
                               [App Opapp [Var (Short «rank»); Var (Short «v4»)];
                                App Opapp [Var (Short «rank»); Var (Short «v2»)]])
                            (Con (SOME (Short «::»))
                               [Var (Short «v4»);
                                App Opapp
                                  [App Opapp
                                     [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v5»)]; Var (Short «v6»)];
                                      Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]; Var (Short «v3»)]])
                            (App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short «ins_tree»); Var (Short «v5»)]; Var (Short «v6»)];
                                   App Opapp
                                     [App Opapp
                                        [App Opapp [App Opapp [Var (Short «link»); Var (Short «v5»)]; Var (Short «v6»)];
                                         Var (Short «v2»)]; Var (Short «v4»)]];
                                App Opapp
                                  [App Opapp
                                     [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v5»)]; Var (Short «v6»)];
                                      Var (Short «v1»)]; Var (Short «v3»)]])))])]))))] «merge» -/
def merge_v : v :=
  Recclosure (merge_env BinomialHeap_env_6 init_env) [((mlit "merge"), (mlit "v5"), ast.Fun (mlit "v6") (ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "v7"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "rank")), ast.Var (Short (mlit "v2"))], ast.App ast.Opapp [ast.Var (Short (mlit "rank")), ast.Var (Short (mlit "v4"))]]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]]]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "rank")), ast.Var (Short (mlit "v4"))], ast.App ast.Opapp [ast.Var (Short (mlit "rank")), ast.Var (Short (mlit "v2"))]]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v3"))]]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "ins_tree")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "link")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v4"))]], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))]])))])]))))] (mlit "merge")
/- HOL4: BinomialHeap_env_7 = write «merge» merge_v BinomialHeap_env_6 -/
def BinomialHeap_env_7 : sem_env v :=
  write (mlit "merge") merge_v BinomialHeap_env_6
/- HOL4: remove_min_tree_v =
  Recclosure (merge_env BinomialHeap_env_7 init_env)
    [(«remove_min_tree»,«v8»,
      Fun «v9»
        (Fun «v»
           (Mat (Var (Short «v»))
              [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
               (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                Mat (Var (Short «v6»))
                  [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v7»); Con (SOME (Short «[]»)) []]);
                   (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                    Let (SOME «v3»)
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «remove_min_tree»); Var (Short «v8»)]; Var (Short «v9»)];
                          Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v4»)]])
                      (Mat (Var (Short «v3»))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           If
                             (App Opapp
                                [App Opapp
                                   [Var (Short «v9»);
                                    App Opapp [Var (Short «v8»); App Opapp [Var (Short «root»); Var (Short «v7»)]]];
                                 App Opapp [Var (Short «v8»); App Opapp [Var (Short «root»); Var (Short «v2»)]]])
                             (Con NONE [Var (Short «v7»); Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v4»)]])
                             (Con NONE [Var (Short «v2»); Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v1»)]]))]))])])))]
    «remove_min_tree» -/
def remove_min_tree_v : v :=
  Recclosure (merge_env BinomialHeap_env_7 init_env) [((mlit "remove_min_tree"), (mlit "v8"), ast.Fun (mlit "v9") (ast.Fun (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con none [ast.Var (Short (mlit "v7")), ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "remove_min_tree")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v9"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v9")), ast.App ast.Opapp [ast.Var (Short (mlit "v8")), ast.App ast.Opapp [ast.Var (Short (mlit "root")), ast.Var (Short (mlit "v7"))]]], ast.App ast.Opapp [ast.Var (Short (mlit "v8")), ast.App ast.Opapp [ast.Var (Short (mlit "root")), ast.Var (Short (mlit "v2"))]]]) (ast.Con none [ast.Var (Short (mlit "v7")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]]) (ast.Con none [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v1"))]]))]))])])))] (mlit "remove_min_tree")
/- HOL4: BinomialHeap_env_8 = write «remove_min_tree» remove_min_tree_v BinomialHeap_env_7 -/
def BinomialHeap_env_8 : sem_env v :=
  write (mlit "remove_min_tree") remove_min_tree_v BinomialHeap_env_7
/- HOL4: find_min_v =
  Closure (merge_env BinomialHeap_env_8 init_env) «v4»
    (Fun «v5»
       (Fun «v6»
          (Let (SOME «v3»)
             (App Opapp
                [App Opapp [App Opapp [Var (Short «remove_min_tree»); Var (Short «v4»)]; Var (Short «v5»)];
                 Var (Short «v6»)])
             (Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],App Opapp [Var (Short «root»); Var (Short «v2»)])])))) -/
def find_min_v : v :=
  Closure (merge_env BinomialHeap_env_8 init_env) (mlit "v4") (ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "remove_min_tree")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.Var (Short (mlit "root")), ast.Var (Short (mlit "v2"))])]))))
/- HOL4: BinomialHeap_env_9 = write «find_min» find_min_v BinomialHeap_env_8 -/
def BinomialHeap_env_9 : sem_env v :=
  write (mlit "find_min") find_min_v BinomialHeap_env_8
/- HOL4: delete_min_v =
  Closure (merge_env BinomialHeap_env_9 init_env) «v6»
    (Fun «v7»
       (Fun «v8»
          (Mat
             (App Opapp
                [App Opapp [App Opapp [Var (Short «remove_min_tree»); Var (Short «v6»)]; Var (Short «v7»)];
                 Var (Short «v8»)])
             [(Pcon NONE [Pvar «v5»; Pvar «v4»],
               Mat (Var (Short «v5»))
                 [(Pcon (SOME (Short «Node»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                   App Opapp
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «merge»); Var (Short «v6»)]; Var (Short «v7»)];
                         App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v1»)]]; Var (Short «v4»)])])]))) -/
def delete_min_v : v :=
  Closure (merge_env BinomialHeap_env_9 init_env) (mlit "v6") (ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "remove_min_tree")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v8"))]) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Node"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "merge")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v7"))], ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v4"))])])])))
/- HOL4: BinomialHeap_env_10 = write «delete_min» delete_min_v BinomialHeap_env_9 -/
def BinomialHeap_env_10 : sem_env v :=
  write (mlit "delete_min") delete_min_v BinomialHeap_env_9
/- HOL4: ∀ffi po.
    BinomialHeap_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def BinomialHeap_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 6, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    BinomialHeap_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def BinomialHeap_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_root_code : ast.exp
  temp_rank_code : ast.exp
  temp_link_code : ast.exp
  temp_is_empty_code : ast.exp
  temp_insert_code : ast.exp
  temp_find_min_code : ast.exp
  temp_empty_code : ast.exp
  temp_delete_min_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: BinomialHeap$@temp____root_code____ : exp -/
def temp_root_code : ast.exp := temporaryCode.temp_root_code
/- HOL4: BinomialHeap$@temp____rank_code____ : exp -/
def temp_rank_code : ast.exp := temporaryCode.temp_rank_code
/- HOL4: BinomialHeap$@temp____link_code____ : exp -/
def temp_link_code : ast.exp := temporaryCode.temp_link_code
/- HOL4: BinomialHeap$@temp____is_empty_code____ : exp -/
def temp_is_empty_code : ast.exp := temporaryCode.temp_is_empty_code
/- HOL4: BinomialHeap$@temp____insert_code____ : exp -/
def temp_insert_code : ast.exp := temporaryCode.temp_insert_code
/- HOL4: BinomialHeap$@temp____find_min_code____ : exp -/
def temp_find_min_code : ast.exp := temporaryCode.temp_find_min_code
/- HOL4: BinomialHeap$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code
/- HOL4: BinomialHeap$@temp____delete_min_code____ : exp -/
def temp_delete_min_code : ast.exp := temporaryCode.temp_delete_min_code

/- HOL4: !get_key leq t h.
  heap_to_bag (ins_tree get_key leq t h) =
  BAG_UNION (tree_to_bag t) (heap_to_bag h) -/
theorem ins_bag : ∀ (get_key : α → β) (leq : β → β → Prop) (t : tree α) (h : List (tree α)),
    heap_to_bag (ins_tree get_key leq t h) = BAG_UNION (tree_to_bag t) (heap_to_bag h) := by
  intro k r t h
  have hl : ∀ a b, tree_to_bag (link k r a b) = BAG_UNION (tree_to_bag a) (tree_to_bag b) := by
    rintro ⟨i,x,s⟩ ⟨j,y,t⟩
    funext z
    rw [link]
    split <;> simp only [tree_to_bag, heap_to_bag, BAG_INSERT, BAG_UNION] <;> grind
  induction h generalizing t with
  | nil => rfl
  | cons a h ih =>
    rw [ins_tree]
    split
    · rfl
    rw [ih,hl,heap_to_bag]
    funext z
    exact Nat.add_assoc _ _ _

/- HOL4: !get_key leq t h.
  WeakLinearOrder leq ∧
  is_heap_ordered_tree get_key leq t ∧
  is_heap_ordered get_key leq h
  ⇒
  is_heap_ordered get_key leq (ins_tree get_key leq t h) -/
theorem ins_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (t : tree α) (h : List (tree α)),
    WeakLinearOrder leq ∧ is_heap_ordered_tree get_key leq t ∧ is_heap_ordered get_key leq h →
    is_heap_ordered get_key leq (ins_tree get_key leq t h) := by
  rintro k r t h ⟨w,a,b⟩
  have link_ok : ∀ a b, is_heap_ordered_tree k r a → is_heap_ordered_tree k r b →
      is_heap_ordered_tree k r (link k r a b) := by
    rintro ⟨n,x,l⟩ ⟨m,y,s⟩ ⟨ol,xl⟩ ⟨os,ys⟩
    have tr := w.1.2.2
    have refl := w.1.1
    have cmp := w.2 (k x) (k y)
    rw [link]
    split
    · refine ⟨⟨⟨os,ys⟩,ol⟩, ?_⟩
      intro z h
      simp only [heap_to_bag,tree_to_bag,BAG_INSERT,BAG_UNION,BAG_IN] at h
      have hz := xl z
      have hy := ys z
      unfold BAG_IN at *
      grind [transitive]
    · refine ⟨⟨⟨ol,xl⟩,os⟩, ?_⟩
      intro z h
      simp only [heap_to_bag,tree_to_bag,BAG_INSERT,BAG_UNION,BAG_IN] at h
      have hz := xl z
      have hy := ys z
      have rr := refl (k y)
      unfold BAG_IN at *
      grind [transitive]
  induction h generalizing t with
  | nil => exact ⟨a,trivial⟩
  | cons u h ih =>
    rw [ins_tree]
    split
    · exact ⟨a,b⟩
    exact ih _ (link_ok _ _ a b.1) b.2

/- HOL4: !get_key leq s h.
  heap_to_bag (insert get_key leq s h) = BAG_INSERT s (heap_to_bag h) -/
theorem insert_bag : ∀ (get_key : α → β) (leq : β → β → Prop) (s : α) (h : List (tree α)),
    heap_to_bag (insert get_key leq s h) = BAG_INSERT s (heap_to_bag h) := by
  intro k r x h
  rw [insert, ins_bag]
  funext z
  simp [tree_to_bag, heap_to_bag, EMPTY_BAG, BAG_UNION, BAG_INSERT]
  grind

/- HOL4: !get_key leq x h.
  WeakLinearOrder leq ∧
  is_heap_ordered get_key leq h
  ⇒
  is_heap_ordered get_key leq (insert get_key leq x h) -/
theorem insert_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (x : α) (h : List (tree α)),
    WeakLinearOrder leq ∧ is_heap_ordered get_key leq h →
    is_heap_ordered get_key leq (insert get_key leq x h) := by
  rintro k r x h ⟨w,o⟩
  apply ins_heap_ordered
  exact ⟨w, by simp [is_heap_ordered_tree, is_heap_ordered, BAG_EVERY, heap_to_bag, BAG_IN, EMPTY_BAG],o⟩

/- HOL4: !get_key leq h1 h2.
  heap_to_bag (merge get_key leq h1 h2) =
  BAG_UNION (heap_to_bag h1) (heap_to_bag h2) -/
theorem merge_bag : ∀ (get_key : α → β) (leq : β → β → Prop) (h1 h2 : List (tree α)),
    heap_to_bag (merge get_key leq h1 h2) = BAG_UNION (heap_to_bag h1) (heap_to_bag h2) := by
  intro k r a b
  have hl : ∀ a b, tree_to_bag (link k r a b) = BAG_UNION (tree_to_bag a) (tree_to_bag b) := by
    rintro ⟨i,x,s⟩ ⟨j,y,t⟩
    funext z
    rw [link]
    split <;> simp only [tree_to_bag, heap_to_bag, BAG_INSERT, BAG_UNION] <;> grind
  fun_induction merge k r a b <;> funext z <;>
    simp_all only [ins_bag, hl, heap_to_bag, BAG_UNION, EMPTY_BAG] <;> omega

/- HOL4: !get_key leq h1 h2.
  WeakLinearOrder leq ∧
  is_heap_ordered get_key leq h1 ∧
  is_heap_ordered get_key leq h2
  ⇒
  is_heap_ordered get_key leq (merge get_key leq h1 h2) -/
theorem merge_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (h1 h2 : List (tree α)),
    WeakLinearOrder leq ∧ is_heap_ordered get_key leq h1 ∧ is_heap_ordered get_key leq h2 →
    is_heap_ordered get_key leq (merge get_key leq h1 h2) := by
  rintro k r s t ⟨w,a,b⟩
  have link_ok : ∀ a b, is_heap_ordered_tree k r a → is_heap_ordered_tree k r b →
      is_heap_ordered_tree k r (link k r a b) := by
    rintro ⟨n,x,l⟩ ⟨m,y,s⟩ ⟨ol,xl⟩ ⟨os,ys⟩
    have tr := w.1.2.2
    have refl := w.1.1
    have cmp := w.2 (k x) (k y)
    rw [link]
    split
    · refine ⟨⟨⟨os,ys⟩,ol⟩, ?_⟩
      intro z h
      simp only [heap_to_bag,tree_to_bag,BAG_INSERT,BAG_UNION,BAG_IN] at h
      have hz := xl z
      have hy := ys z
      unfold BAG_IN at *
      grind [transitive]
    · refine ⟨⟨⟨ol,xl⟩,os⟩, ?_⟩
      intro z h
      simp only [heap_to_bag,tree_to_bag,BAG_INSERT,BAG_UNION,BAG_IN] at h
      have hz := xl z
      have hy := ys z
      have rr := refl (k y)
      unfold BAG_IN at *
      grind [transitive]
  fun_induction merge k r s t <;> simp only [is_heap_ordered] at *
  all_goals grind [→ ins_heap_ordered]

/- HOL4: ∀get_key leq h t h'.
  WeakLinearOrder leq ∧
  (h ≠ []) ∧
  is_heap_ordered get_key leq h ∧
  ((t,h') = remove_min_tree get_key leq h)
  ⇒
  is_heap_ordered get_key leq h' ∧
  is_heap_ordered_tree get_key leq t ∧
  (heap_to_bag h = BAG_UNION (heap_to_bag h') (tree_to_bag t)) ∧
  (!y. BAG_IN y (heap_to_bag h') ⇒ leq (get_key (root t)) (get_key y)) -/
theorem remove_min_tree_thm [Nonempty α] :
    ∀ (get_key : α → β) (leq : β → β → Prop) (h : List (tree α)) (t : tree α) (h' : List (tree α)),
    WeakLinearOrder leq ∧ h ≠ [] ∧ is_heap_ordered get_key leq h ∧
      (t, h') = remove_min_tree get_key leq h →
    is_heap_ordered get_key leq h' ∧
    is_heap_ordered_tree get_key leq t ∧
    heap_to_bag h = BAG_UNION (heap_to_bag h') (tree_to_bag t) ∧
    (∀ y, BAG_IN y (heap_to_bag h') → leq (get_key (root t)) (get_key y)) := by
  intro k r h t ts
  induction h generalizing t ts with
  | nil => simp
  | cons a l ih =>
    rintro ⟨w,_,⟨oa,ol⟩,e⟩
    cases l with
    | nil =>
      simp only [remove_min_tree, Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      simp [oa, is_heap_ordered, heap_to_bag, BAG_IN, BAG_UNION, EMPTY_BAG]
      funext y; exact Nat.add_comm _ _
    | cons b l =>
      rw [remove_min_tree] at e
      generalize he : remove_min_tree k r (b :: l) = p at e
      obtain ⟨u,us⟩ := p
      obtain ⟨o',ou,eb,low⟩ := ih _ _ ⟨w,by simp,ol,he.symm⟩
      have tr := w.1.2.2
      have below : ∀ z, is_heap_ordered_tree k r z → ∀ y, BAG_IN y (tree_to_bag z) → r (k (root z)) (k y) := by
        rintro ⟨n,x,c⟩ ⟨_,hx⟩ y hy
        simp only [tree_to_bag,BAG_INSERT,BAG_IN] at hy
        by_cases h : y = x
        · subst y; exact w.1.1 _
        exact hx _ (by simpa [h] using hy)
      dsimp only at e
      split at e
      · cases e
        refine ⟨ol,oa,?_,?_⟩
        · funext z; rw [heap_to_bag]; exact Nat.add_comm _ _
        intro y hy
        rw [eb] at hy
        simp only [BAG_IN,BAG_UNION] at hy
        have f := low y
        have g := below u ou y
        simp only [BAG_IN] at f g
        grind [transitive]
      · cases e
        refine ⟨⟨oa,o'⟩,ou,?_,?_⟩
        · rw [heap_to_bag,eb,heap_to_bag]
          funext z; exact (Nat.add_assoc _ _ _).symm
        intro y hy
        simp only [heap_to_bag,BAG_IN,BAG_UNION] at hy
        have f := low y
        have g := below a oa y
        have cmp := w.2 (k (root a)) (k (root t))
        simp only [BAG_IN] at f g
        grind [transitive]

/- HOL4: !h get_key leq.
  WeakLinearOrder leq ∧ (h ≠ []) ∧ is_heap_ordered get_key leq h
  ⇒
  BAG_IN (find_min get_key leq h) (heap_to_bag h) ∧
  (!y. BAG_IN y (heap_to_bag h)
       ⇒
       leq (get_key (find_min get_key leq h)) (get_key y)) -/
theorem find_min_correct [Nonempty α] :
    ∀ (h : List (tree α)) (get_key : α → β) (leq : β → β → Prop),
    WeakLinearOrder leq ∧ h ≠ [] ∧ is_heap_ordered get_key leq h →
    BAG_IN (find_min get_key leq h) (heap_to_bag h) ∧
    (∀ y, BAG_IN y (heap_to_bag h) → leq (get_key (find_min get_key leq h)) (get_key y)) := by
  rintro h k r ⟨w,ne,o⟩
  unfold find_min
  generalize eq : remove_min_tree k r h = p
  obtain ⟨⟨n,x,l⟩,ts⟩ := p
  obtain ⟨_,⟨_,a⟩,e,b⟩ := remove_min_tree_thm k r h _ _ ⟨w,ne,o,eq.symm⟩
  simp only [e,BAG_UNION,tree_to_bag,BAG_INSERT,BAG_IN,root]
  constructor
  · simp; omega
  intro y hy
  have u := a y
  have v := b y
  have z := w.1.1 (k x)
  simp only [BAG_IN,root] at u v
  grind

/- HOL4: !get_key leq l.
  is_heap_ordered get_key leq l ⇒ is_heap_ordered get_key leq (REVERSE l) -/
theorem reverse_heap_ordered : ∀ (get_key : α → β) (leq : β → β → Prop) (l : List (tree α)),
    is_heap_ordered get_key leq l → is_heap_ordered get_key leq (REVERSE l) := by
  intro k r l
  have app : ∀ a b, is_heap_ordered k r a → is_heap_ordered k r b → is_heap_ordered k r (a ++ b) := by
    intro a b
    induction a <;> simp_all [is_heap_ordered]
  induction l with
  | nil => exact id
  | cons a l ih =>
    rintro ⟨h,t⟩
    rw [REVERSE, List.reverse_cons]
    exact app _ _ (ih t) ⟨h,trivial⟩

/- HOL4: !h1 h2. heap_to_bag (h1++h2) = BAG_UNION (heap_to_bag h1) (heap_to_bag h2) -/
theorem append_bag : ∀ h1 h2 : List (tree α),
    heap_to_bag (h1 ++ h2) = BAG_UNION (heap_to_bag h1) (heap_to_bag h2) := by
  intro a b
  induction a <;> funext z <;> simp_all [heap_to_bag, BAG_UNION, EMPTY_BAG, Nat.add_assoc]

/- HOL4: !l. heap_to_bag (REVERSE l) = heap_to_bag l -/
theorem reverse_bag : ∀ l : List (tree α), heap_to_bag (REVERSE l) = heap_to_bag l := by
  intro l
  unfold REVERSE
  induction l <;> funext z <;> simp_all [append_bag, heap_to_bag, BAG_UNION, EMPTY_BAG, Nat.add_comm]

/- HOL4: !h get_key leq.
  WeakLinearOrder leq ∧ (h ≠ []) ∧ is_heap_ordered get_key leq h
  ⇒
  is_heap_ordered get_key leq (delete_min get_key leq h) ∧
  (heap_to_bag (delete_min get_key leq h) =
   BAG_DIFF (heap_to_bag h) (EL_BAG (find_min get_key leq h))) -/
theorem delete_min_correct [Nonempty α] :
    ∀ (h : List (tree α)) (get_key : α → β) (leq : β → β → Prop),
    WeakLinearOrder leq ∧ h ≠ [] ∧ is_heap_ordered get_key leq h →
    is_heap_ordered get_key leq (delete_min get_key leq h) ∧
    heap_to_bag (delete_min get_key leq h) =
      BAG_DIFF (heap_to_bag h) (EL_BAG (find_min get_key leq h)) := by
  rintro h k r ⟨w,ne,o⟩
  generalize eq : remove_min_tree k r h = p
  obtain ⟨⟨n,x,l⟩,ts⟩ := p
  obtain ⟨ot,⟨ol,_⟩,e,_⟩ := remove_min_tree_thm k r h _ _ ⟨w,ne,o,eq.symm⟩
  unfold delete_min find_min
  rw [eq]
  constructor
  · exact merge_heap_ordered k r _ _ ⟨w,reverse_heap_ordered k r _ ol,ot⟩
  · simp only [merge_bag, reverse_bag, e, tree_to_bag, root]
    funext z
    simp only [BAG_UNION, BAG_DIFF, EL_BAG, BAG_INSERT, EMPTY_BAG]
    grind

/- HOL4: !x. x ≠ 0 ⇒ (2 ** x MOD 2 = 0) -/
theorem exp2_mod2 : ∀ x : Nat, x ≠ 0 → 2 ^ x % 2 = 0 := by
  intro n h
  cases n <;> simp_all [Nat.pow_succ]

/- HOL4: !t. is_binomial_tree t ⇒ (heap_tree_size t = 2 ** rank t) -/
theorem is_binomial_tree_size : ∀ t : tree α,
    is_binomial_tree t → heap_tree_size t = 2 ^ rank t := by
  intro t
  fun_induction is_binomial_tree t with
  | case1 n x => simp [is_binomial_tree, heap_tree_size, heap_size, rank]; grind
  | case2 n x t ts i j =>
    rintro ⟨_,hn,h,e,h'⟩
    have a := i h
    rw [e] at a
    have b := j h'
    simp only [heap_tree_size, rank] at b
    rw [heap_tree_size,heap_size,rank]
    cases n with
    | zero => contradiction
    | succ n => simp only [Nat.succ_sub_one,Nat.pow_succ] at a b ⊢; omega

/- HOL4: transitive ($< : num->num->bool) -/
theorem trans_less : transitive (fun x y : Nat => x < y) := by
  exact fun _ _ _ => Nat.lt_trans

/- HOL4: transitive ($> : num->num->bool) -/
theorem trans_great : transitive (fun x y : Nat => x > y) := by
  exact fun _ _ _ a b => Nat.lt_trans b a

/- HOL4: !get_key leq t1 t2.
  is_binomial_tree t1 ∧ is_binomial_tree t2 ∧ (rank t1 = rank t2)
  ⇒
  is_binomial_tree (link get_key leq t1 t2) ∧
  (rank (link get_key leq t1 t2) = rank t1 + 1) -/
theorem link_binomial_tree : ∀ (get_key : α → β) (leq : β → β → Prop) (t1 t2 : tree α),
    is_binomial_tree t1 ∧ is_binomial_tree t2 ∧ rank t1 = rank t2 →
    is_binomial_tree (link get_key leq t1 t2) ∧
    rank (link get_key leq t1 t2) = rank t1 + 1 := by
  rintro k r ⟨n,x,s⟩ ⟨m,y,t⟩ ⟨a,b,h⟩
  simp only [rank] at h
  subst m
  have step : ∀ (x : α) s, is_binomial_tree (Node n x s) → SORTED (fun x y : Nat => x > y) (n :: MAP rank s) := by
    intro z l e
    cases l with
    | nil => simp [MAP, SORTED]
    | cons u us =>
      rw [is_binomial_tree] at e
      simp only [MAP, List.map_cons, SORTED] at *
      grind
  rw [link]
  split <;> rw [is_binomial_tree] <;> simp [rank, MAP, a, b, step _ _ a, step _ _ b]

/- HOL4: !get_key leq t h.
  is_binomial_tree t ∧
  is_binomial_heap h ∧
  (!t'. MEM t' h ⇒ rank t ≤ rank t')
  ⇒
  is_binomial_heap (ins_tree get_key leq t h) ∧
  (!r. (r < rank t) ⇒ EVERY (\t'. r < rank t') (ins_tree get_key leq t h)) -/
end BinomialHeap

namespace Aux.M7PartD
open HOL BinomialHeap 
variable {α : Type}

theorem everyMem {p : α → Prop} {l : List α} :
    EVERY p l ↔ ∀ x, MEM x l → p x := by
  induction l <;> simp [EVERY, MEM, *]

theorem binCons {a : tree α} {l : List (tree α)} :
    is_binomial_heap (a :: l) ↔ is_binomial_tree a ∧ is_binomial_heap l ∧
      EVERY (fun b => rank a < rank b) l := by
  induction l generalizing a with
  | nil => simp [is_binomial_heap, EVERY, MAP, SORTED]
  | cons b l ih =>
    have step : is_binomial_heap (a :: b :: l) ↔
        is_binomial_tree a ∧ is_binomial_heap (b :: l) ∧ rank a < rank b := by
      simp only [is_binomial_heap, MAP, List.map_cons, EVERY, SORTED]
      exact ⟨fun ⟨⟨x,y⟩,z,w⟩ => ⟨x,⟨y,w⟩,z⟩, fun ⟨x,⟨y,w⟩,z⟩ => ⟨⟨x,y⟩,z,w⟩⟩
    rw [step, EVERY]
    refine ⟨fun ⟨x,y,z⟩ => ⟨x,y,z,?_⟩, fun ⟨x,y,z,_⟩ => ⟨x,y,z⟩⟩
    exact everyMem.mpr fun t ht => Nat.lt_trans z (everyMem.mp ((ih.mp y).2.2) t ht)

end Aux.M7PartD

namespace BinomialHeap
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}
open _root_.Aux.M7PartD

theorem ins_binomial_heap :
    ∀ (get_key : α → β) (leq : β → β → Prop) (t : tree α) (h : List (tree α)),
    is_binomial_tree t ∧ is_binomial_heap h ∧ (∀ t', MEM t' h → rank t ≤ rank t') →
    is_binomial_heap (ins_tree get_key leq t h) ∧
    (∀ r, r < rank t → EVERY (fun t' => r < rank t') (ins_tree get_key leq t h)) := by
  intro k r t l
  induction l generalizing t with
  | nil => simp [ins_tree, binCons, EVERY, is_binomial_heap, SORTED, MAP]
  | cons a l ih =>
    rintro ⟨ht,h,bound⟩
    obtain ⟨ha,hl,hg⟩ := binCons.mp h
    rw [ins_tree]
    split
    · rename_i e
      have gt : EVERY (fun b => rank t < rank b) (a :: l) :=
        ⟨e,everyMem.mpr fun b hb => Nat.lt_trans e (everyMem.mp hg b hb)⟩
      exact ⟨binCons.mpr ⟨ht,h,gt⟩, fun n hn =>
        ⟨hn,everyMem.mpr fun b hb => Nat.lt_trans hn (everyMem.mp gt b hb)⟩⟩
    · have eq : rank t = rank a := by have := bound a (by simp [MEM]); omega
      obtain ⟨ok,rk⟩ := link_binomial_tree k r t a ⟨ht,ha,eq⟩
      obtain ⟨p,q⟩ := ih _ ⟨ok,hl,fun b hb => by
        rw [rk, eq]; exact everyMem.mp hg b hb⟩
      exact ⟨p, fun n hn => q n (by omega)⟩

/- HOL4: !get_key leq h1 h2.
  is_binomial_heap h1 ∧ is_binomial_heap h2
  ⇒
  is_binomial_heap (merge get_key leq h1 h2) ∧
  (!r.
    EVERY (\t. r < rank t) h1 ∧ EVERY (\t. r < rank t) h2
    ⇒
    EVERY (\t. r < rank t) (merge get_key leq h1 h2)) -/
theorem merge_binomial_heap : ∀ (get_key : α → β) (leq : β → β → Prop) (h1 h2 : List (tree α)),
    is_binomial_heap h1 ∧ is_binomial_heap h2 →
    is_binomial_heap (merge get_key leq h1 h2) ∧
    (∀ r, EVERY (fun t => r < rank t) h1 ∧ EVERY (fun t => r < rank t) h2 →
      EVERY (fun t => r < rank t) (merge get_key leq h1 h2)) := by
  intro k r s t
  fun_induction merge k r s t
  · exact fun h => ⟨h.1,fun _ e => e.1⟩
  · exact fun h => ⟨h.2,fun _ e => e.2⟩
  · rename_i a l b m lt ih
    rintro ⟨ha,hb⟩
    obtain ⟨x,y,z⟩ := binCons.mp ha
    obtain ⟨p,q⟩ := ih ⟨y,hb⟩
    have g := (binCons.mp hb).2.2
    refine ⟨binCons.mpr ⟨x,p,q _ ⟨z,lt,?_⟩⟩, fun n h => ⟨h.1.1,q n ⟨h.1.2,h.2⟩⟩⟩
    exact everyMem.mpr fun t ht => Nat.lt_trans lt (everyMem.mp g t ht)
  · rename_i a l b m _ lt ih
    rintro ⟨ha,hb⟩
    obtain ⟨x,y,z⟩ := binCons.mp hb
    obtain ⟨p,q⟩ := ih ⟨ha,y⟩
    have g := (binCons.mp ha).2.2
    refine ⟨binCons.mpr ⟨x,p,q _ ⟨⟨lt,?_⟩,z⟩⟩, fun n h => ⟨h.2.1,q n ⟨h.1,h.2.2⟩⟩⟩
    exact everyMem.mpr fun t ht => Nat.lt_trans lt (everyMem.mp g t ht)
  · rename_i a l b m _ _ ih
    rintro ⟨ha,hb⟩
    obtain ⟨x,y,z⟩ := binCons.mp ha
    obtain ⟨x',y',z'⟩ := binCons.mp hb
    have eq : rank a = rank b := by omega
    obtain ⟨p,q⟩ := ih ⟨y,y'⟩
    obtain ⟨ok,rk⟩ := link_binomial_tree k r a b ⟨x,x',eq⟩
    rw [← eq] at z'
    obtain ⟨u,v⟩ := ins_binomial_heap k r _ _ ⟨ok,p,fun t ht => by
      rw [rk]; exact everyMem.mp (q _ ⟨z,z'⟩) t ht⟩
    exact ⟨u,fun n h => v n (by have hn : n < rank a := h.1.1; omega)⟩

/- HOL4: !get_key leq x h.
  is_binomial_heap h ⇒ is_binomial_heap (insert get_key leq x h) -/
theorem insert_binomial_heap :
    ∀ (get_key : α → β) (leq : β → β → Prop) (x : α) (h : List (tree α)),
    is_binomial_heap h → is_binomial_heap (insert get_key leq x h) := by
  intro k r x h e
  exact (ins_binomial_heap k r (Node 0 x []) h ⟨by simp [is_binomial_tree],e,fun _ _ => Nat.zero_le _⟩).1

/- HOL4: !get_key leq h t h'.
  (h ≠ []) ∧ is_binomial_heap h ∧ ((t,h') = remove_min_tree get_key leq h)
  ⇒
  PERM (t::h') h ∧ is_binomial_tree t ∧ is_binomial_heap h' -/
theorem remove_min_binomial_heap [Nonempty α] :
    ∀ (get_key : α → β) (leq : β → β → Prop) (h : List (tree α)) (t : tree α) (h' : List (tree α)),
    h ≠ [] ∧ is_binomial_heap h ∧ (t, h') = remove_min_tree get_key leq h →
    PERM (t :: h') h ∧ is_binomial_tree t ∧ is_binomial_heap h' := by
  intro k r h t l
  suffices g : ∀ (s : List (tree α)) a b, s ≠ [] ∧ is_binomial_heap s ∧
      (a,b) = remove_min_tree k r s →
      (a :: b).Perm s ∧ is_binomial_tree a ∧ is_binomial_heap b by
    intro h'
    obtain ⟨p,q⟩ := g _ _ _ h'
    refine ⟨?_,q⟩
    clear h'
    generalize t :: l = u at p ⊢
    intro x
    induction p with
    | nil => rfl
    | cons _ _ ih => simp only [FILTER, ih]
    | swap a b l =>
      simp only [FILTER]
      split <;> split <;> simp_all
    | trans _ _ i j => exact i.trans j
  intro s
  induction s with
  | nil => simp
  | cons a s ih =>
    rintro t l ⟨_,h,e⟩
    obtain ⟨ha,hs,hg⟩ := binCons.mp h
    cases s with
    | nil =>
      rw [remove_min_tree] at e
      cases e
      exact ⟨.refl _,ha,hs⟩
    | cons b s =>
      obtain ⟨u,v,eq⟩ : ∃ u v, (u,v) = remove_min_tree k r (b::s) := ⟨_,_,rfl⟩
      obtain ⟨p,hu,hv⟩ := ih u v ⟨by simp,hs,eq⟩
      simp only [remove_min_tree, ← eq] at e
      split at e
      · cases e; exact ⟨.refl _,ha,hs⟩
      · cases e
        exact ⟨(List.Perm.swap _ _ _).trans (p.cons a),hu,binCons.mpr
          ⟨ha,hv,everyMem.mpr fun x hx => everyMem.mp hg x (p.mem_iff.mp (List.mem_cons_of_mem _ hx))⟩⟩

/- HOL4: !n a l. is_binomial_tree (Node n a l) ⇒ is_binomial_heap (REVERSE l) -/
theorem delete_lem : ∀ (n : Nat) (a : α) (l : List (tree α)),
    is_binomial_tree (Node n a l) → is_binomial_heap (REVERSE l) := by
  have snoc : ∀ (l : List (tree α)) (a : tree α), is_binomial_heap l → is_binomial_tree a →
      (∀ t, MEM t l → rank t < rank a) → is_binomial_heap (l ++ [a]) := by
    intro l a
    induction l with
    | nil =>
      intro _ ha _
      exact binCons.mpr ⟨ha,⟨trivial,trivial⟩,trivial⟩
    | cons x xs ih =>
      intro h ha g
      obtain ⟨hx,hl,hg⟩ := binCons.mp h
      refine binCons.mpr ⟨hx, ih hl ha (fun t ht => g t (List.mem_cons_of_mem _ ht)),everyMem.mpr ?_⟩
      intro t ht
      rcases List.mem_append.mp ht with e|e
      · exact everyMem.mp hg _ e
      · rw [List.mem_singleton.mp e]; exact g x (by simp [MEM])
  intro n a l
  suffices g : is_binomial_tree (Node n a l) →
      is_binomial_heap (REVERSE l) ∧ ∀ t, MEM t l → rank t < n from fun h => (g h).1
  induction l generalizing n with
  | nil => simp [is_binomial_heap,REVERSE,MAP,SORTED,EVERY,MEM]
  | cons x l ih =>
    rw [is_binomial_tree]
    rintro ⟨_,hn,hx,hr,hl⟩
    obtain ⟨h,g⟩ := ih _ hl
    rw [REVERSE, List.reverse_cons]
    refine ⟨snoc _ _ h hx ?_,?_⟩
    · intro t ht; rw [hr]; exact g t (List.mem_reverse.mp ht)
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|e
      · omega
      · have := g t e; omega

/- HOL4: !get_key leq h.
  (h ≠ []) ∧ is_binomial_heap h
  ⇒
  is_binomial_heap (delete_min get_key leq h) -/
theorem delete_min_binomial_heap [Nonempty α] :
    ∀ (get_key : α → β) (leq : β → β → Prop) (h : List (tree α)),
    h ≠ [] ∧ is_binomial_heap h → is_binomial_heap (delete_min get_key leq h) := by
  rintro k r h ⟨ne,b⟩
  obtain ⟨⟨n,x,l⟩,ts,e⟩ : ∃ a t, (a,t) = remove_min_tree k r h := ⟨_,_,rfl⟩
  obtain ⟨_,a,t⟩ := remove_min_binomial_heap k r h _ _ ⟨ne,b,e⟩
  unfold delete_min
  rw [← e]
  exact (merge_binomial_heap k r _ _ ⟨delete_lem _ _ _ a,t⟩).1

/- HOL4: !get_key leq h. remove_min_tree_side get_key leq h = (h ≠ []) -/
theorem remove_min_tree_side_thm : ∀ (get_key : α → β) (leq : β → β → Prop) (h : List (tree α)),
    remove_min_tree_side get_key leq h ↔ h ≠ [] := by
  intro k r h
  fun_induction remove_min_tree_side k r h <;> simp_all [remove_min_tree_side]

/- HOL4: (BINOMIALHEAP_TREE_TYPE a ⟶ a) root root_v -/
theorem root_v_thm (a : α → v → Prop) : Arrow (BINOMIALHEAP_TREE_TYPE a) a root root_v := by
  unfold root_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u ⟨n,x,l⟩ hu
  rw [BINOMIALHEAP_TREE_TYPE] at hu
  obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hu
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Node") 6 0)) [i,j,k])
  · rw [Eval_Var_SIMP, if_pos rfl]
  rintro _ rfl s
  have look : nsLookup (merge_env BinomialHeap_env_2 init_env).c (Short (mlit "Node")) =
      some (3, TypeStamp (mlit "Node") 6 0) := by
    unfold merge_env BinomialHeap_env_2 BinomialHeap_env_1 BinomialHeap_env_0 BinomialHeap_env
    simp only [write_cons,write]
    cases ListProg_env_81.c; cases init_env.c
    simp [nsAppend,nsSing,nsLookup,ALOOKUP]
  constructor
  · simp [MAP,can_pmatch_all,pmatch,write,look,same_type,same_ctor,LENGTH,pmatch_list]
  · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,write,show nsLookup (merge_env BinomialHeap_env_2 init_env).c (Short (implode (HOL.lit "Node"))) = _ from look,same_type,
      same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    exact Eval_Var_Short _ _ hj _ _ (by cases (merge_env BinomialHeap_env_2 init_env).v; simp +decide [nsLookup,nsAppend,nsBind,alist_to_ns,ALOOKUP,mlit])

/- HOL4: [PRECONDITION (remove_min_tree_side v8 v9 v)]
  ⊢ (Eq (a ⟶ b) v8 ⟶ Eq (b ⟶ b ⟶ BOOL) v9 ⟶ Eq (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)) v ⟶
 PAIR_TYPE (BINOMIALHEAP_TREE_TYPE a) (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a))) remove_min_tree remove_min_tree_v -/
end BinomialHeap

namespace Aux.M7PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog BinomialHeap
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
variable {α β : Type} {a : α → v → Prop} {e : sem_env v} {p q r : ast.exp}

theorem binConsEval {x : α} {xs : List α} {p q : ast.exp}
    (h : nsLookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (hp : Eval e p (a x)) (hq : Eval e q (LIST_TYPE a xs)) :
    Eval e (ast.Con (some (Short (mlit "::"))) [p,q]) (LIST_TYPE a (x::xs)) := by
  apply Eval_Con _ _ _ [(a x,p),(LIST_TYPE a xs,q)] (TypeStamp (mlit "::") 1 1)
  refine ⟨h,⟨hp,hq,trivial⟩,?_⟩
  rintro (_|⟨i,_|⟨j,_|os⟩⟩) h <;> simp [LIST_REL] at h
  exact ⟨i,j,rfl,h⟩

theorem binNilEval (h : nsLookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0)) :
    Eval e (ast.Con (some (Short (mlit "[]"))) []) (LIST_TYPE a []) := by
  apply Eval_Con _ _ _ [] (TypeStamp (mlit "[]") 1 0)
  refine ⟨h,trivial,?_⟩
  intro vs g
  cases vs <;> simp [LIST_REL,LIST_TYPE] at g ⊢

end Aux.M7PartD

namespace BinomialHeap
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}
open _root_.Aux.M7PartD

theorem remove_min_tree_v_thm [Nonempty α] (a : α → v → Prop) (b : β → v → Prop)
    (v8 : α → β) (v9 : β → β → Prop) (v : List (tree α))
    (h : PRECONDITION (remove_min_tree_side v8 v9 v)) :
    Arrow (ml_translator.Eq (Arrow a b) v8) (Arrow (ml_translator.Eq (Arrow b (Arrow b BOOL)) v9)
      (Arrow (ml_translator.Eq (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)) v)
        (PAIR_TYPE (BINOMIALHEAP_TREE_TYPE a) (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)))))
      remove_min_tree remove_min_tree_v := by
  let T := BINOMIALHEAP_TREE_TYPE a
  let H := LIST_TYPE T
  let P := PAIR_TYPE T H
  let E := merge_env BinomialHeap_env_7 init_env
  let base := write (mlit "remove_min_tree") remove_min_tree_v E
  let body := match remove_min_tree_v with
    | .Recclosure _ [(_,_,.Fun _ (.Fun _ t))] _ => t
    | _ => ast.Var (Short (mlit "remove_min_tree"))
  let g := v8
  let c := v9
  have step : ∀ l, (∀ vg vc vl, Arrow a b g vg → Arrow b (Arrow b BOOL) c vc → H l vl →
        ml_translator.Eval (write (mlit "v") vl (write (mlit "v9") vc (write (mlit "v8") vg base)))
          body (P (remove_min_tree g c l))) →
      Arrow (ml_translator.Eq (Arrow a b) g) (Arrow (ml_translator.Eq (Arrow b (Arrow b BOOL)) c)
        (Arrow (ml_translator.Eq H l) P)) remove_min_tree remove_min_tree_v := by
    rintro l f _ vg ⟨rfl,hg⟩ rs po
    have ev : ml_translator.Eval (write (mlit "v8") vg base)
        (ast.Fun (mlit "v9") (ast.Fun (mlit "v") body))
        (Arrow (ml_translator.Eq (Arrow b (Arrow b BOOL)) c)
          (Arrow (ml_translator.Eq H l) P) (remove_min_tree g)) := by
      apply Eval_Fun
      rintro vc _ ⟨rfl,hc⟩
      apply Eval_Fun
      rintro vl _ ⟨rfl,hl⟩
      exact f vg vc vl hg hc hl
    obtain ⟨w,m,p,hw,hv⟩ := ev rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,remove_min_tree_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have h0 : nsLookup base.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1
  change remove_min_tree_side g c v at h
  induction v with
  | nil => simp [remove_min_tree_side] at h
  | cons x xs ih =>
    apply step
    intro vg vc vl hg hc hl
    unfold H at hl
    rw [LIST_TYPE] at hl
    obtain ⟨i,j,rfl,hx,hxs⟩ := hl
    simp only [body,remove_min_tree_v]
    have ev : ∀ (n : mlstring) (x : semanticPrimitives.v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP,if_pos rfl]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    apply Aux.M5PartA.matEval (P := fun w => w = j)
    · apply Eval_Var_Short (fun w => w = j) j rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    rintro _ rfl t
    cases xs
    all_goals
      rw [LIST_TYPE] at hxs
      first | subst j | obtain ⟨k,z,rfl,hy,hys⟩ := hxs
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      rw [remove_min_tree]
    · apply pairEval
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · exact binNilEval h0
    rename_i y ys
    rw [remove_min_tree_side] at h
    apply Aux.M5PartA.letEval (P := P (remove_min_tree g c (y :: ys)))
    · apply Eval_Arrow (ml_translator.Eq H (y :: ys)) _ (remove_min_tree g c)
      apply Eval_Arrow (ml_translator.Eq (Arrow b (Arrow b BOOL)) c) _ (remove_min_tree g)
      apply Eval_Arrow (ml_translator.Eq (Arrow a b) g) _ remove_min_tree
      · apply Eval_Var_Short _ _ (ih h.2); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Eq; apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Eq; apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      apply Eval_Eq
      apply binConsEval
      · exact h1
      · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hys; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro w hw
    cases he : remove_min_tree g c (y :: ys) with
    | mk u l =>
      rw [he] at hw
      obtain ⟨d,f,rfl,hu,hl⟩ := hw
      change T u d at hu
      change H l f at hl
      apply Aux.M5PartA.matEval (P := fun w => w = Conv none [d,f])
      · apply Eval_Var_Short (fun w => w = _) _ rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      rintro _ rfl st
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,mlit,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      apply Aux.M5PartA.ifBool (p := c (g (root x)) (g (root u)))
      · apply Eval_Arrow b BOOL
        · apply Eval_Arrow b (Arrow b BOOL)
          · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          apply Eval_Arrow a b
          · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          apply Eval_Arrow T
          · apply Eval_Var_Short _ _ (root_v_thm a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        apply Eval_Arrow a b
        · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        apply Eval_Arrow T
        · apply Eval_Var_Short _ _ (root_v_thm a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hu; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · intro hp; simp only [if_pos hp]
        apply pairEval
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        apply binConsEval
        · exact h1
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hys; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      intro hp; simp only [if_neg hp]
      apply pairEval
      · apply Eval_Var_Short _ _ hu; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      apply binConsEval
      · exact h1
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: (BINOMIALHEAP_TREE_TYPE a ⟶ NUM) rank rank_v -/
theorem rank_v_thm (a : α → v → Prop) : Arrow (BINOMIALHEAP_TREE_TYPE a) NUM rank rank_v := by
  unfold rank_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u ⟨n,x,l⟩ hu
  rw [BINOMIALHEAP_TREE_TYPE] at hu
  obtain ⟨i,j,k,rfl,hi,hj,hk⟩ := hu
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Node") 6 0)) [i,j,k])
  · rw [Eval_Var_SIMP, if_pos rfl]
  rintro _ rfl s
  have look : nsLookup (merge_env BinomialHeap_env_1 init_env).c (Short (mlit "Node")) =
      some (3, TypeStamp (mlit "Node") 6 0) := by
    unfold merge_env BinomialHeap_env_1 BinomialHeap_env_0 BinomialHeap_env
    simp only [write_cons,write]
    cases ListProg_env_81.c; cases init_env.c
    simp [nsAppend,nsSing,nsLookup,ALOOKUP]
  constructor
  · simp [MAP,can_pmatch_all,pmatch,write,look,same_type,same_ctor,LENGTH,pmatch_list]
  · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,write,show nsLookup (merge_env BinomialHeap_env_1 init_env).c (Short (implode (HOL.lit "Node"))) = _ from look,same_type,
      same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    exact Eval_Var_Short _ _ hi _ _ (by cases (merge_env BinomialHeap_env_1 init_env).v; simp +decide [nsLookup,nsAppend,nsBind,alist_to_ns,ALOOKUP,mlit])

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ LIST_TYPE (BINOMIALHEAP_TREE_TYPE a) ⟶ LIST_TYPE (BINOMIALHEAP_TREE_TYPE a) ⟶
 LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)) merge merge_v -/
end BinomialHeap

namespace Aux.M7PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog BinomialHeap
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
variable {α β : Type} {a : α → v → Prop} {e : sem_env v} {p q r : ast.exp}

theorem binNode {n : Nat} {x : α} {l : List (tree α)}
    (h : nsLookup e.c (Short (mlit "Node")) = some (3,TypeStamp (mlit "Node") 6 0))
    (hn : Eval e p (NUM n)) (hx : Eval e q (a x))
    (hl : Eval e r (BinomialHeap.Aux.BINOMIALHEAP_TREE_TYPE_list a l)) :
    Eval e (ast.Con (some (Short (mlit "Node"))) [p,q,r]) (BINOMIALHEAP_TREE_TYPE a (Node n x l)) := by
  apply Eval_Con _ _ _ [(NUM n,p),(a x,q),(BinomialHeap.Aux.BINOMIALHEAP_TREE_TYPE_list a l,r)]
    (TypeStamp (mlit "Node") 6 0)
  refine ⟨h,⟨hn,hx,hl,trivial⟩,?_⟩
  rintro (_|⟨i,_|⟨j,_|⟨k,_|ks⟩⟩⟩) g <;> simp [LIST_REL] at g
  exact ⟨i,j,k,rfl,g⟩

theorem binChildren {t : tree α} {l : List (tree α)}
    (h : nsLookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (ht : Eval e p (BINOMIALHEAP_TREE_TYPE a t))
    (hl : Eval e q (BinomialHeap.Aux.BINOMIALHEAP_TREE_TYPE_list a l)) :
    Eval e (ast.Con (some (Short (mlit "::"))) [p,q])
      (BinomialHeap.Aux.BINOMIALHEAP_TREE_TYPE_list a (t :: l)) := by
  apply Eval_Con _ _ _ [(BINOMIALHEAP_TREE_TYPE a t,p),(BinomialHeap.Aux.BINOMIALHEAP_TREE_TYPE_list a l,q)]
    (TypeStamp (mlit "::") 1 1)
  refine ⟨h,⟨ht,hl,trivial⟩,?_⟩
  rintro (_|⟨i,_|⟨j,_|js⟩⟩) g <;> simp [LIST_REL] at g
  exact ⟨i,j,rfl,g⟩

theorem binLink (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow (BINOMIALHEAP_TREE_TYPE a) (Arrow (BINOMIALHEAP_TREE_TYPE a)
        (BINOMIALHEAP_TREE_TYPE a)))) link link_v := by
  unfold link_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro vg g hg
  apply Eval_Fun
  intro vc c hc
  apply Eval_Fun
  rintro u ⟨m,x,l⟩ hu
  apply Eval_Fun
  rintro w ⟨n,y,r⟩ hw
  rw [BINOMIALHEAP_TREE_TYPE] at hu hw
  obtain ⟨i,j,k,rfl,hm,hx,hl⟩ := hu
  obtain ⟨d,f,z,rfl,hn,hy,hr⟩ := hw
  have node : nsLookup (merge_env BinomialHeap_env_3 init_env).c (Short (mlit "Node")) =
      some (3,TypeStamp (mlit "Node") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have cons : nsLookup (merge_env BinomialHeap_env_3 init_env).c (Short (mlit "::")) =
      some (2,TypeStamp (mlit "::") 1 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at node
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Node") 6 0)) [i,j,k])
  · apply Eval_Var_Short (fun y => y = _) _ rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ rfl s
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,node,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    write,node,same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  apply Aux.M5PartA.matEval (P := fun v => v = Conv (some (TypeStamp (mlit "Node") 6 0)) [d,f,z])
  · apply Eval_Var_Short (fun y => y = _) _ rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ rfl t
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,mlit,node,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    node,same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  rw [link]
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
  · intro h; rw [if_pos h]
    apply binNode
    · exact node
    · apply Eval_NUM_ADD
      · apply Eval_Var_Short _ _ hm; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      exact Eval_Val_NUM _ 1
    · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    apply binChildren
    · exact cons
    · apply binNode
      · exact node
      · apply Eval_Var_Short _ _ hn; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · intro h; rw [if_neg h]
    apply binNode
    · exact node
    · apply Eval_NUM_ADD
      · apply Eval_Var_Short _ _ hm; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      exact Eval_Val_NUM _ 1
    · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    apply binChildren
    · exact cons
    · apply binNode
      · exact node
      · apply Eval_Var_Short _ _ hm; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

theorem binIns (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow (BINOMIALHEAP_TREE_TYPE a) (Arrow (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a))
        (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a))))) ins_tree ins_tree_v := by
  let T := BINOMIALHEAP_TREE_TYPE a
  let H := LIST_TYPE T
  let E := merge_env BinomialHeap_env_4 init_env
  let body := match ins_tree_v with
    | .Recclosure _ [(_,_,.Fun _ (.Fun _ (.Fun _ t)))] _ => t
    | _ => ast.Var (Short (mlit "ins_tree"))
  let base := write (mlit "ins_tree") ins_tree_v E
  let run := fun (l : tree α) (r : heap α) =>
    ∀ (g : α → β) (c : β → β → Prop) vg vc vl vr,
    Arrow a b g vg → Arrow b (Arrow b BOOL) c vc → T l vl → H r vr →
    ml_translator.Eval (write (mlit "v5") vr (write (mlit "v6") vl
      (write (mlit "v4") vc (write (mlit "v3") vg base)))) body (H (ins_tree g c l r))
  have curry : ∀ (L : tree α → v → Prop) (R : heap α → semanticPrimitives.v → Prop),
      (∀ l r, ∀ (g : α → β) (c : β → β → Prop) vg vc vl vr,
        Arrow a b g vg → Arrow b (Arrow b BOOL) c vc → L l vl → R r vr →
        ml_translator.Eval (write (mlit "v5") vr (write (mlit "v6") vl
          (write (mlit "v4") vc (write (mlit "v3") vg base)))) body (H (ins_tree g c l r))) →
      Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL)) (Arrow L (Arrow R H))) ins_tree ins_tree_v := by
    intro L R h g vg hg rs po
    have ev : ml_translator.Eval (write (mlit "v3") vg base)
        (ast.Fun (mlit "v4") (ast.Fun (mlit "v6") (ast.Fun (mlit "v5") body)))
        (Arrow (Arrow b (Arrow b BOOL)) (Arrow L (Arrow R H)) (ins_tree g)) := by
      apply Eval_Fun
      intro vc c hc
      apply Eval_Fun
      intro vl l hl
      apply Eval_Fun
      intro vr r hr
      exact h l r g c vg vc vl vr hg hc hl hr
    obtain ⟨w,m,p,hw,hv⟩ := ev rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,ins_tree_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have lift : ∀ l r, run l r →
      Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
        (Arrow (ml_translator.Eq T l) (Arrow (ml_translator.Eq H r) H))) ins_tree ins_tree_v := by
    intro l r h
    apply curry
    rintro _ _ g c vg vc vl vr hg hc ⟨rfl,hl⟩ ⟨rfl,hr⟩
    exact h g c vg vc vl vr hg hc hl hr
  have h0 : nsLookup base.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1
  suffices all : ∀ r l, run l r from curry T H (fun l r => all r l)
  intro r
  induction r with
  | nil | cons t ts ih =>
    intro l g c vg vc vl vr hg hc hl hr
    have ev : ∀ (n : mlstring) (x : v) e,
        Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP,if_pos rfl]
    unfold H at hr
    rw [LIST_TYPE] at hr
    first | subst vr | obtain ⟨i,j,rfl,hi,hj⟩ := hr
    simp only [body,ins_tree_v]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    rw [ins_tree]
    first
    | apply binConsEval
      · exact h1
      · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · exact binNilEval h0
    | apply Aux.M5PartA.ifBool (p := rank l < rank t)
      · apply Eval_NUM_LESS
        · apply Eval_Arrow T
          · apply Eval_Var_Short _ _ (rank_v_thm a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        apply Eval_Arrow T
        · apply Eval_Var_Short _ _ (rank_v_thm a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · intro h; rw [if_pos h]
        apply binConsEval
        · exact h1
        · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        apply binConsEval
        · exact h1
        · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      intro h; rw [if_neg h]
      apply Eval_Arrow (ml_translator.Eq H ts)
      apply Eval_Arrow (ml_translator.Eq T (link g c l t))
      apply Eval_Arrow (Arrow b (Arrow b BOOL))
      apply Eval_Arrow (Arrow a b)
      · apply Eval_Var_Short _ _ (lift _ _ (ih (link g c l t))); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Eq
        apply Eval_Arrow T
        apply Eval_Arrow T
        apply Eval_Arrow (Arrow b (Arrow b BOOL))
        apply Eval_Arrow (Arrow a b)
        · apply Eval_Var_Short _ _ (binLink a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Eq
        apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

end Aux.M7PartD

namespace BinomialHeap
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β φ : Type}
open _root_.Aux.M7PartD

theorem merge_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)) (Arrow (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a))
        (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a))))) merge merge_v := by
  set_option maxHeartbeats 12000000 in
  let T := BINOMIALHEAP_TREE_TYPE a
  let H := LIST_TYPE T
  let E := merge_env BinomialHeap_env_6 init_env
  let body := match merge_v with
    | .Recclosure _ [(_,_,.Fun _ (.Fun _ (.Fun _ t)))] _ => t
    | _ => ast.Var (Short (mlit "merge"))
  let base := write (mlit "merge") merge_v E
  let run := fun (l r : heap α) =>
    ∀ (g : α → β) (c : β → β → Prop) vg vc vl vr,
    Arrow a b g vg → Arrow b (Arrow b BOOL) c vc → H l vl → H r vr →
    ml_translator.Eval (write (mlit "v8") vr (write (mlit "v7") vl
      (write (mlit "v6") vc (write (mlit "v5") vg base)))) body (H (merge g c l r))
  have curry : ∀ (L R : heap α → semanticPrimitives.v → Prop),
      (∀ l r, ∀ (g : α → β) (c : β → β → Prop) vg vc vl vr,
        Arrow a b g vg → Arrow b (Arrow b BOOL) c vc → L l vl → R r vr →
        ml_translator.Eval (write (mlit "v8") vr (write (mlit "v7") vl
          (write (mlit "v6") vc (write (mlit "v5") vg base)))) body (H (merge g c l r))) →
      Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL)) (Arrow L (Arrow R H))) merge merge_v := by
    intro L R h g vg hg rs po
    have ev : ml_translator.Eval (write (mlit "v5") vg base)
        (ast.Fun (mlit "v6") (ast.Fun (mlit "v7") (ast.Fun (mlit "v8") body)))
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
  have h0 : nsLookup base.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1) := by
    change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1
  suffices all : ∀ d : Nat, ∀ l r : heap α, l.length + r.length < d → run l r from
    curry H H (fun l r => all _ l r (Nat.lt_succ_self _))
  intro d
  induction d with
  | zero => intro l r h; omega
  | succ d ih =>
    intro l r less g c vg vc vl vr hg hc hl hr
    have ev : ∀ (n : mlstring) (x : v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP,if_pos rfl]
    simp only [body,merge_v]
    cases r with
    | nil | cons y ys =>
      unfold H at hr
      rw [LIST_TYPE] at hr
      first | subst vr | obtain ⟨i,j,rfl,hi,hj⟩ := hr
      apply Aux.M5PartA.matEval (ev _ _ _)
      rintro _ rfl s
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      first
      | rw [merge]; apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      | apply Aux.M5PartA.matEval (P := fun z => z = vl)
        · apply Eval_Var_Short (fun z => z = vl) vl rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        rintro _ rfl t
        cases l with
        | nil | cons x xs =>
          unfold H at hl
          rw [LIST_TYPE] at hl
          first | subst vl | obtain ⟨k,o,rfl,hk,ho⟩ := hl
          constructor
          · simp +decide [MAP,can_pmatch_all,pmatch,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
          simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
            h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
          refine ⟨_,_,?_,fun _ => rfl⟩
          rw [merge]
          first
          | apply binConsEval
            · exact h1
            · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          | apply Aux.M5PartA.ifBool (p := rank x < rank y)
            · apply Eval_NUM_LESS
              · apply Eval_Arrow T
                · apply Eval_Var_Short _ _ (rank_v_thm a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
                · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              apply Eval_Arrow T
              · apply Eval_Var_Short _ _ (rank_v_thm a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · intro h; rw [if_pos h]
              apply binConsEval
              · exact h1
              · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              apply Eval_Arrow (ml_translator.Eq H (y :: ys))
              apply Eval_Arrow (ml_translator.Eq H (xs))
              apply Eval_Arrow (Arrow b (Arrow b BOOL))
              apply Eval_Arrow (Arrow a b)
              · apply Eval_Var_Short _ _ (lift (xs) (y :: ys) (ih _ _ (by simp only [List.length_cons] at less ⊢; omega))); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Eq; apply Eval_Var_Short _ _ ho; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              apply Eval_Eq
              apply binConsEval
              · exact h1
              · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            intro h; rw [if_neg h]
            apply Aux.M5PartA.ifBool (p := rank y < rank x)
            · apply Eval_NUM_LESS
              · apply Eval_Arrow T
                · apply Eval_Var_Short _ _ (rank_v_thm a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
                · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              apply Eval_Arrow T
              · apply Eval_Var_Short _ _ (rank_v_thm a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · intro h'; rw [if_pos h']
              apply binConsEval
              · exact h1
              · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              apply Eval_Arrow (ml_translator.Eq H (ys))
              apply Eval_Arrow (ml_translator.Eq H (x :: xs))
              apply Eval_Arrow (Arrow b (Arrow b BOOL))
              apply Eval_Arrow (Arrow a b)
              · apply Eval_Var_Short _ _ (lift (x :: xs) (ys) (ih _ _ (by simp only [List.length_cons] at less ⊢; omega))); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Eq
                apply binConsEval
                · exact h1
                · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
                · apply Eval_Var_Short _ _ ho; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Eq; apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            intro h'; rw [if_neg h']
            apply Eval_Arrow H
            apply Eval_Arrow T
            apply Eval_Arrow (Arrow b (Arrow b BOOL))
            apply Eval_Arrow (Arrow a b)
            · apply Eval_Var_Short _ _ (binIns a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Arrow T
              apply Eval_Arrow T
              apply Eval_Arrow (Arrow b (Arrow b BOOL))
              apply Eval_Arrow (Arrow a b)
              · apply Eval_Var_Short _ _ (binLink a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hk; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
              · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            apply Eval_Arrow (ml_translator.Eq H (ys))
            apply Eval_Arrow (ml_translator.Eq H (xs))
            apply Eval_Arrow (Arrow b (Arrow b BOOL))
            apply Eval_Arrow (Arrow a b)
            · apply Eval_Var_Short _ _ (lift (xs) (ys) (ih _ _ (by simp only [List.length_cons] at less ⊢; omega))); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Eq; apply Eval_Var_Short _ _ ho; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
            · apply Eval_Eq; apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ BINOMIALHEAP_TREE_TYPE a ⟶ BINOMIALHEAP_TREE_TYPE a ⟶ BINOMIALHEAP_TREE_TYPE a) link link_v -/
theorem link_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow (BINOMIALHEAP_TREE_TYPE a) (Arrow (BINOMIALHEAP_TREE_TYPE a)
        (BINOMIALHEAP_TREE_TYPE a)))) link link_v := by
  exact binLink a b

/- HOL4: (LIST_TYPE a ⟶ BOOL) is_empty is_empty_v -/
theorem is_empty_v_thm (a : α → v → Prop) : Arrow (LIST_TYPE a) BOOL is_empty is_empty_v := by
  unfold is_empty_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u t hu
  cases t <;> rw [LIST_TYPE] at hu
  all_goals first | subst u | obtain ⟨i,j,rfl,hi,hj⟩ := hu
  all_goals
    have ev : ∀ (n : mlstring) (x : v) e,
        ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
      intros; rw [Eval_Var_SIMP, if_pos rfl]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    have look :
        nsLookup (merge_env BinomialHeap_env init_env).c (Short (mlit "[]")) =
          some (0, TypeStamp (mlit "[]") 1 0) ∧
        nsLookup (merge_env BinomialHeap_env init_env).c (Short (mlit "::")) =
          some (2, TypeStamp (mlit "::") 1 1) := by
      change nsLookup («namespace».Bind _ _) _ = _ ∧ nsLookup («namespace».Bind _ _) _ = _
      simp +decide [nsLookup,ALOOKUP,mlit]
    simp only [mlit] at look
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,look.1,look.2,same_type,same_ctor,LENGTH,pmatch_list]
    · simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,look.1,look.2,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      first | exact Eval_Val_BOOL_T _ | exact Eval_Val_BOOL_F _

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ a ⟶ LIST_TYPE (BINOMIALHEAP_TREE_TYPE a) ⟶ LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)) insert
  insert_v -/
theorem insert_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow a (Arrow (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a))
        (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a))))) insert insert_v := by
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
  let T := BINOMIALHEAP_TREE_TYPE a
  apply Eval_Arrow (LIST_TYPE T)
  apply Eval_Arrow T
  apply Eval_Arrow (Arrow b (Arrow b BOOL))
  apply Eval_Arrow (Arrow a b)
  · apply Eval_Var_Short _ _ (binIns a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply binNode
    · change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · exact Eval_Val_NUM _ 0
    · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    apply Eval_Con _ _ _ [] (TypeStamp (mlit "[]") 1 0)
    refine ⟨?_,trivial,?_⟩
    · change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro vs g
    cases vs <;> simp [LIST_REL,BinomialHeap.Aux.BINOMIALHEAP_TREE_TYPE_list] at g ⊢
  · apply Eval_Var_Short _ _ ht; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: ((a ⟶ b) ⟶ (b ⟶ b ⟶ BOOL) ⟶ BINOMIALHEAP_TREE_TYPE a ⟶ LIST_TYPE (BINOMIALHEAP_TREE_TYPE a) ⟶
 LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)) ins_tree ins_tree_v -/
theorem ins_tree_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a b) (Arrow (Arrow b (Arrow b BOOL))
      (Arrow (BINOMIALHEAP_TREE_TYPE a) (Arrow (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a))
        (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a))))) ins_tree ins_tree_v := by
  exact binIns a b

/- HOL4: [PRECONDITION (find_min_side v4 v5 v6)]
  ⊢ (Eq (a ⟶ b) v4 ⟶ Eq (b ⟶ b ⟶ BOOL) v5 ⟶ Eq (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)) v6 ⟶ a) find_min find_min_v -/
theorem find_min_v_thm [Nonempty α] (a : α → v → Prop) (b : β → v → Prop)
    (v4 : α → β) (v5 : β → β → Prop) (v6 : List (tree α))
    (h : PRECONDITION (find_min_side v4 v5 v6)) :
    Arrow (ml_translator.Eq (Arrow a b) v4) (Arrow (ml_translator.Eq (Arrow b (Arrow b BOOL)) v5)
      (Arrow (ml_translator.Eq (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)) v6) a))
      find_min find_min_v := by
  let g := v4
  let c := v5
  let l := v6
  let T := BINOMIALHEAP_TREE_TYPE a
  let H := LIST_TYPE T
  unfold find_min_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro vg _ ⟨rfl,hg⟩
  apply Eval_Fun
  rintro vc _ ⟨rfl,hc⟩
  apply Eval_Fun
  rintro vl _ ⟨rfl,hl⟩
  unfold find_min
  apply Aux.M5PartA.letEval (P := PAIR_TYPE T H (remove_min_tree g c l))
  · apply Eval_Arrow (ml_translator.Eq H l) _ (remove_min_tree g c)
    apply Eval_Arrow (ml_translator.Eq (Arrow b (Arrow b BOOL)) c) _ (remove_min_tree g)
    apply Eval_Arrow (ml_translator.Eq (Arrow a b) g) _ remove_min_tree
    · apply Eval_Var_Short _ _ (remove_min_tree_v_thm a b g c l h); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Eq; apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Eq; apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    apply Eval_Eq
    apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  intro w hw
  obtain ⟨i,j,rfl,hi,hj⟩ := hw
  apply Aux.M5PartA.matEval (P := fun w => w = Conv none [i,j])
  · apply Eval_Var_Short (fun w => w = _) _ rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ rfl s
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,mlit,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  apply Eval_Arrow T _ root
  · apply Eval_Var_Short _ _ (root_v_thm a); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  · apply Eval_Var_Short _ _ hi; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: LIST_TYPE a empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) : LIST_TYPE a empty empty_v := by
  rfl

/- HOL4: [PRECONDITION (delete_min_side v6 v7 v8)]
  ⊢ (Eq (a ⟶ b) v6 ⟶ Eq (b ⟶ b ⟶ BOOL) v7 ⟶ Eq (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)) v8 ⟶
 LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)) delete_min delete_min_v -/
theorem delete_min_v_thm [Nonempty α] (a : α → v → Prop) (b : β → v → Prop)
    (v6 : α → β) (v7 : β → β → Prop) (v8 : List (tree α))
    (h : PRECONDITION (delete_min_side v6 v7 v8)) :
    Arrow (ml_translator.Eq (Arrow a b) v6) (Arrow (ml_translator.Eq (Arrow b (Arrow b BOOL)) v7)
      (Arrow (ml_translator.Eq (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)) v8)
        (LIST_TYPE (BINOMIALHEAP_TREE_TYPE a)))) delete_min delete_min_v := by
  let g := v6
  let c := v7
  let l := v8
  let T := BINOMIALHEAP_TREE_TYPE a
  let H := LIST_TYPE T
  unfold delete_min_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro vg _ ⟨rfl,hg⟩
  apply Eval_Fun
  rintro vc _ ⟨rfl,hc⟩
  apply Eval_Fun
  rintro vl _ ⟨rfl,hl⟩
  unfold delete_min
  apply Aux.M5PartA.matEval (P := PAIR_TYPE T H (remove_min_tree g c l))
  · apply Eval_Arrow (ml_translator.Eq H l) _ (remove_min_tree g c)
    apply Eval_Arrow (ml_translator.Eq (Arrow b (Arrow b BOOL)) c) _ (remove_min_tree g)
    apply Eval_Arrow (ml_translator.Eq (Arrow a b) g) _ remove_min_tree
    · apply Eval_Var_Short _ _ (remove_min_tree_v_thm a b g c l h); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Eq; apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Eq; apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    apply Eval_Eq
    apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ ⟨i,j,rfl,hi,hj⟩ s
  constructor
  · simp +decide [MAP,can_pmatch_all,pmatch,mlit,same_type,same_ctor,LENGTH,pmatch_list]
  simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
    same_type,same_ctor,LENGTH,pmatch_list]
  refine ⟨_,_,?_,fun _ => rfl⟩
  apply Aux.M5PartA.matEval (P := fun w => w = i)
  · apply Eval_Var_Short (fun w => w = i) i rfl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
  rintro _ rfl t
  cases he : remove_min_tree g c l with
  | mk u ts =>
    rw [he] at hi hj
    cases u with
    | Node m x xs =>
      change BINOMIALHEAP_TREE_TYPE a (Node m x xs) _ at hi
      rw [BINOMIALHEAP_TREE_TYPE] at hi
      obtain ⟨d,f,z,rfl,hd,hf,hz⟩ := hi
      have node : nsLookup (merge_env BinomialHeap_env_9 init_env).c (Short (mlit "Node")) =
          some (3,TypeStamp (mlit "Node") 6 0) := by
        change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      simp only [mlit] at node
      constructor
      · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,node,same_type,same_ctor,LENGTH,pmatch_list]
      simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
        write,node,same_type,same_ctor,LENGTH,pmatch_list]
      refine ⟨_,_,?_,fun _ => rfl⟩
      apply Eval_Arrow H
      apply Eval_Arrow H
      apply Eval_Arrow (Arrow b (Arrow b BOOL))
      apply Eval_Arrow (Arrow a b)
      · apply Eval_Var_Short _ _ (merge_v_thm a b); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hg; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Arrow H _ REVERSE
        · apply Eval_Var_general _ _ _ (revList T)
          change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
          change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        have conv : ∀ ys w, BinomialHeap.Aux.BINOMIALHEAP_TREE_TYPE_list a ys w → H ys w := by
          intro ys
          induction ys with
          | nil => intro w h; exact h
          | cons u us ih =>
            intro w h
            rw [BinomialHeap.Aux.BINOMIALHEAP_TREE_TYPE_list] at h
            obtain ⟨p,q,rfl,hp,hq⟩ := h
            exact ⟨p,q,rfl,hp,ih q hq⟩
        apply Eval_Var_Short _ _ (conv _ _ hz); change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hj; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

end BinomialHeap

