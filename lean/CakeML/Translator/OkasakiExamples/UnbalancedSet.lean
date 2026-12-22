-- Translation of CakeML `translator/okasaki-examples/UnbalancedSetScript.sml` (milestone 7).
import CakeML.Translator.OkasakiExamples.OkasakiMisc
import CakeML.Basis.ListProg
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace UnbalancedSet
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg (ListProg_env_81)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

/- HOL4: Datatype:
  tree = Empty | Tree tree 'a tree -/
inductive tree (α : Type) where
  | Empty : tree α
  | Tree : (tree α) → α → (tree α) → tree α
instance {α : Type} : Nonempty (tree α) := ⟨.Empty⟩
export tree (Empty Tree)
/- HOL4: (∀v f. tree_CASE Empty v f = v) ∧ ∀a0 a1 a2 v f. tree_CASE (Tree a0 a1 a2) v f = f a0 a1 a2 -/
def tree_CASE {α ρ : Type} : tree α → (ρ) → ((tree α) → α → (tree α) → ρ) → ρ
  | .Empty, v, f => v
  | .Tree a0 a1 a2, v, f => f a0 a1 a2
/- HOL4: (∀f0. tree_size f0 Empty = 0) ∧
  ∀f0 a0 a1 a2. tree_size f0 (Tree a0 a1 a2) = 1 + tree_size f0 a0 + f0 a1 + tree_size f0 a2 -/
def tree_size  {α : Type} (f0 : α → Nat) : tree α → Nat
  | .Empty => 0
  | .Tree a0 a1 a2 => ((1 + (tree_size f0 a0)) + (f0 a1)) + (tree_size f0 a2)
/- HOL4: treeMAP f Empty = Empty ∧ treeMAP f (Tree a0 a1 a2) = Tree (treeMAP f a0) (f a1) (treeMAP f a2) -/
def treeMAP {α β : Type} (f : α → β) : tree α → tree β
  | .Empty => Empty
  | .Tree a0 a1 a2 => Tree (treeMAP f a0) (f a1) (treeMAP f a2)
/- HOL4: treeSET Empty = ∅ ∧ treeSET (Tree a0 a1 a2) = a1 INSERT treeSET a0 ∪ treeSET a2 -/
def treeSET {α : Type} : tree α → set α
  | .Empty => EMPTY
  | .Tree a0 a1 a2 => INSERT a1 (UNION (treeSET a0) (treeSET a2))
/- HOL4: treeREL = (λR x y. ∃z. (∀p. p ∈ treeSET z ⇒ R (FST p) (SND p)) ∧ treeMAP FST z = x ∧ treeMAP SND z = y) -/
def treeREL {α β : Type} (R : α → β → Prop) (x : tree α) (y : tree β) : Prop :=
  ∃ z : tree (α × β), (∀ p, p ∈ treeSET z → R p.1 p.2) ∧ treeMAP Prod.fst z = x ∧ treeMAP Prod.snd z = y
def Aux.tree_from {α : Type} : Unit ⊕ ((tree α) × α × (tree α)) → tree α
  | .inl () => .Empty 
  | .inr ((x0, x1, x2)) => .Tree x0 x1 x2
def Aux.tree_layerSET {α : Type} : Unit ⊕ ((tree α) × α × (tree α)) → set α
  | .inl () => EMPTY
  | .inr ((x0, x1, x2)) => (UNION (UNION (treeSET x0) (INSERT x1 EMPTY)) (treeSET x2))
/- HOL4: ∀f af. treeMAP f (tree_CONS af) = tree_CONS (SUM_MAP I (treeMAP f ## f ## treeMAP f) af) -/
/- HOL4: ∀af.
    treeSET (tree_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setSND)) ∘
       setR) af ∪
    BIGUNION
      (IMAGE treeSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘
             setR) af)) -/
structure Aux.treeLayer where
  pack : {α : Type} → Unit ⊕ ((tree α) × α × (tree α)) → tree α
  natural : ∀ {α β : Type} (f : α → β) (x : Unit ⊕ ((tree α) × α × (tree α))),
    treeMAP f (pack x) = pack ((Sum.map _root_.id (Prod.map (treeMAP f) (Prod.map f (treeMAP f)))) x)
  support : ∀ {α : Type} (x : Unit ⊕ ((tree α) × α × (tree α))), treeSET (pack x) = Aux.tree_layerSET x
def Aux.tree_layer : Aux.treeLayer :=
  Classical.choice ⟨⟨Aux.tree_from, by
    intro α β f x
    rcases x with ⟨⟩ | ⟨x0, x1, x2⟩ <;> simp [Aux.tree_from, treeMAP, Prod.map, Sum.map], by
    intro α x
    rcases x with ⟨⟩ | ⟨x0, x1, x2⟩ <;> (funext y; simp [Aux.tree_from, treeSET, Aux.tree_layerSET, UNION, INSERT, EMPTY, or_comm, or_left_comm, or_assoc])⟩⟩
/- HOL4: ∀f af. treeMAP f (tree_CONS af) = tree_CONS (SUM_MAP I (treeMAP f ## f ## treeMAP f) af) -/
def tree_CONS {α : Type} : Unit ⊕ ((tree α) × α × (tree α)) → tree α := Aux.tree_layer.pack

/- HOL4: tree_to_set Empty = ∅ ∧ ∀t1 x t2. tree_to_set (Tree t1 x t2) = {x} ∪ tree_to_set t1 ∪ tree_to_set t2 -/
def tree_to_set : tree α → set α
  | .Empty => EMPTY
  | .Tree t1 x t2 => UNION (UNION (INSERT x EMPTY) (tree_to_set t1)) (tree_to_set t2)
/- HOL4: (∀lt. is_bst lt Empty ⇔ T) ∧
  ∀lt t1 x t2.
    is_bst lt (Tree t1 x t2) ⇔
    is_bst lt t1 ∧ is_bst lt t2 ∧ (∀y. y ∈ tree_to_set t1 ⇒ lt y x) ∧ ∀y. y ∈ tree_to_set t2 ⇒ lt x y -/
def is_bst (lt : α → α → Prop) : tree α → Prop
  | .Empty => True
  | .Tree t1 x t2 => (is_bst lt t1) ∧ ((is_bst lt t2) ∧ ((∀ y, (y ∈ (tree_to_set t1)) → (lt y x)) ∧ (∀ y, (y ∈ (tree_to_set t2)) → (lt x y))))
/- HOL4: empty = Empty -/
def empty : tree α :=
  Empty
/- HOL4: (∀lt x. member lt x Empty ⇔ F) ∧
  ∀lt x a y b. member lt x (Tree a y b) ⇔ if lt x y then member lt x a else if lt y x then member lt x b else T -/
def member (lt : α → α → Prop) (x : α) : tree α → Prop
  | .Empty => False
  | .Tree a y b => if lt x y then member lt x a else if lt y x then member lt x b else True
/- HOL4: (∀lt x. insert lt x Empty = Tree Empty x Empty) ∧
  ∀lt x a y b.
    insert lt x (Tree a y b) =
    if lt x y then Tree (insert lt x a) y b else if lt y x then Tree a y (insert lt x b) else Tree a y b -/
def insert (lt : α → α → Prop) (x : α) : tree α → tree α
  | .Empty => Tree Empty x Empty
  | .Tree a y b => if lt x y then Tree (insert lt x a) y b else if lt y x then Tree a y (insert lt x b) else Tree a y b

/- HOL4: (∀t_'a_v. UNBALANCEDSET_TREE_v t_'a_v Empty = Conv (SOME (TypeStamp «Empty» 6 0)) []) ∧
  ∀t_'a_v t a t0.
    UNBALANCEDSET_TREE_v t_'a_v (Tree t a t0) =
    Conv (SOME (TypeStamp «Tree» 6 1)) [UNBALANCEDSET_TREE_v t_'a_v t; t_'a_v a; UNBALANCEDSET_TREE_v t_'a_v t0] -/
def UNBALANCEDSET_TREE_v (t_'a_v : α → v) : tree α → v
  | .Empty => Conv (some (TypeStamp (mlit "Empty") 6 0)) []
  | .Tree t a t0 => Conv (some (TypeStamp (mlit "Tree") 6 1)) [UNBALANCEDSET_TREE_v t_'a_v t, t_'a_v a, UNBALANCEDSET_TREE_v t_'a_v t0]
/- HOL4: (∀a v. UNBALANCEDSET_TREE_TYPE a Empty v ⇔ v = Conv (SOME (TypeStamp «Empty» 6 0)) []) ∧
  ∀a x_3_x2_1_ x_2_x2_2_ x_1_x2_3_ v.
    UNBALANCEDSET_TREE_TYPE a (Tree x_3_x2_1_ x_2_x2_2_ x_1_x2_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Tree» 6 1)) [v1_1; v1_2; v1_3] ∧ UNBALANCEDSET_TREE_TYPE a x_3_x2_1_ v1_1 ∧
      a x_2_x2_2_ v1_2 ∧ UNBALANCEDSET_TREE_TYPE a x_1_x2_3_ v1_3 -/
def UNBALANCEDSET_TREE_TYPE (a : α → v → Prop) : tree α → v → Prop
  | .Empty, v => v = (Conv (some (TypeStamp (mlit "Empty") 6 0)) [])
  | .Tree x_3_x2_1_ x_2_x2_2_ x_1_x2_3_, v => ∃ v1_1 v1_2 v1_3, (v = (Conv (some (TypeStamp (mlit "Tree") 6 1)) [v1_1, v1_2, v1_3])) ∧ ((UNBALANCEDSET_TREE_TYPE a x_3_x2_1_ v1_1) ∧ ((a x_2_x2_2_ v1_2) ∧ (UNBALANCEDSET_TREE_TYPE a x_1_x2_3_ v1_3)))
/- HOL4: empty_v, specified by the saved theorem UNBALANCEDSET_TREE_TYPE a empty empty_v (which determines it) -/
def empty_v : v := UNBALANCEDSET_TREE_v (α := v) id empty
/- HOL4: ∀po. empty_refs po = [] -/
def empty_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure emptyOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: empty_po (a constant without a saved equation) -/
def empty_po := (Classical.choice (inferInstance : Nonempty emptyOracle)).fn
/- HOL4: UnbalancedSet_env =
  write_cons «Tree» (3,TypeStamp «Tree» 6 1) (write_cons «Empty» (0,TypeStamp «Empty» 6 0) ListProg_env_81) -/
def UnbalancedSet_env : sem_env v :=
  write_cons (mlit "Tree") (3, TypeStamp (mlit "Tree") 6 1) (write_cons (mlit "Empty") (0, TypeStamp (mlit "Empty") 6 0) ListProg_env_81)
/- HOL4: UnbalancedSet_env_0 = write «empty» empty_v UnbalancedSet_env -/
def UnbalancedSet_env_0 : sem_env v :=
  write (mlit "empty") empty_v UnbalancedSet_env
/- HOL4: member_1_v =
  Recclosure (merge_env UnbalancedSet_env_0 init_env)
    [(«member_1»,«v4»,
      Fun «v6»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Empty»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                If (App Opapp [App Opapp [Var (Short «v4»); Var (Short «v6»)]; Var (Short «v2»)])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «member_1»); Var (Short «v4»)]; Var (Short «v6»)];
                      Var (Short «v3»)])
                  (If (App Opapp [App Opapp [Var (Short «v4»); Var (Short «v2»)]; Var (Short «v6»)])
                     (App Opapp
                        [App Opapp [App Opapp [Var (Short «member_1»); Var (Short «v4»)]; Var (Short «v6»)];
                         Var (Short «v1»)]) (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))])))]
    «member_1» -/
def member_1_v : v :=
  Recclosure (merge_env UnbalancedSet_env_0 init_env) [((mlit "member_1"), (mlit "v4"), ast.Fun (mlit "v6") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.App (ast.Test (ast.Compare ast.Lt) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "member_1")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v3"))]) (ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v6"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "member_1")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))]) (ast.App (ast.Test (ast.Compare ast.Leq) ast.IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])))])))] (mlit "member_1")
/- HOL4: UnbalancedSet_env_1 = write «member_1» member_1_v UnbalancedSet_env_0 -/
def UnbalancedSet_env_1 : sem_env v :=
  write (mlit "member_1") member_1_v UnbalancedSet_env_0
/- HOL4: insert_v =
  Recclosure (merge_env UnbalancedSet_env_1 init_env)
    [(«insert»,«v4»,
      Fun «v6»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Empty»)) [],
                Con (SOME (Short «Tree»))
                  [Con (SOME (Short «Empty»)) []; Var (Short «v6»); Con (SOME (Short «Empty»)) []]);
               (Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                If (App Opapp [App Opapp [Var (Short «v4»); Var (Short «v6»)]; Var (Short «v2»)])
                  (Con (SOME (Short «Tree»))
                     [App Opapp
                        [App Opapp [App Opapp [Var (Short «insert»); Var (Short «v4»)]; Var (Short «v6»)];
                         Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])
                  (If (App Opapp [App Opapp [Var (Short «v4»); Var (Short «v2»)]; Var (Short «v6»)])
                     (Con (SOME (Short «Tree»))
                        [Var (Short «v3»); Var (Short «v2»);
                         App Opapp
                           [App Opapp [App Opapp [Var (Short «insert»); Var (Short «v4»)]; Var (Short «v6»)];
                            Var (Short «v1»)]])
                     (Con (SOME (Short «Tree»)) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])))])))] «insert» -/
def insert_v : v :=
  Recclosure (merge_env UnbalancedSet_env_1 init_env) [((mlit "insert"), (mlit "v4"), ast.Fun (mlit "v6") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "Empty"))) [], ast.Con (some (Short (mlit "Tree"))) [ast.Con (some (Short (mlit "Empty"))) [], ast.Var (Short (mlit "v6")), ast.Con (some (Short (mlit "Empty"))) []]), (ast.Pcon (some (Short (mlit "Tree"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Tree"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v6"))]) (ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "insert")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))]]) (ast.Con (some (Short (mlit "Tree"))) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))])))] (mlit "insert")
/- HOL4: UnbalancedSet_env_2 = write «insert» insert_v UnbalancedSet_env_1 -/
def UnbalancedSet_env_2 : sem_env v :=
  write (mlit "insert") insert_v UnbalancedSet_env_1
/- HOL4: ∀ffi po.
    UnbalancedSet_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def UnbalancedSet_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    UnbalancedSet_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := empty_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def UnbalancedSet_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [], ffi := x.1, next_type_stamp := 7, next_exn_stamp := 4, eval_state := none, ptr_eq_oracle := empty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_empty_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: UnbalancedSet$@temp____empty_code____ : exp -/
def temp_empty_code : ast.exp := temporaryCode.temp_empty_code

/- HOL4: !lt t x.
  StrongLinearOrder lt ∧ is_bst lt t
  ⇒
  (member lt x t <=> x ∈ tree_to_set t) -/
theorem member_correct : ∀ (lt : α → α → Prop) (t : tree α) (x : α),
    StrongLinearOrder lt ∧ is_bst lt t → (member lt x t ↔ x ∈ tree_to_set t) := by
  rintro r t x ⟨w,h⟩
  induction t with
  | Empty => exact Iff.rfl
  | Tree a y b ia ib =>
    obtain ⟨ha,hb,la,lb⟩ := h
    rw [member]
    change _ ↔ ((x = y ∨ False) ∨ x ∈ tree_to_set a) ∨ x ∈ tree_to_set b
    have cmp := w.2 x y
    have tr := w.1.2 x y x
    have ne := w.1.1 x
    grind

/- HOL4: ∀lt x t.
  StrongLinearOrder lt
  ⇒
  (tree_to_set (insert lt x t) = {x} ∪ tree_to_set t) -/
theorem insert_set : ∀ (lt : α → α → Prop) (x : α) (t : tree α),
    StrongLinearOrder lt →
    tree_to_set (insert lt x t) = UNION (INSERT x EMPTY) (tree_to_set t) := by
  intro r x t w
  induction t with
  | Empty =>
    funext z
    simp [insert,tree_to_set,UNION,EMPTY,INSERT]
  | Tree a y b ia ib =>
    rw [insert]
    have cmp := w.2 x y
    split <;> try split
    all_goals funext z; apply propext; simp [tree_to_set,ia,ib,UNION,INSERT,EMPTY] <;> grind

/- HOL4: !lt x t.
  StrongLinearOrder lt ∧ is_bst lt t
  ⇒
  is_bst lt (insert lt x t) -/
theorem insert_is_bst : ∀ (lt : α → α → Prop) (x : α) (t : tree α),
    StrongLinearOrder lt ∧ is_bst lt t → is_bst lt (insert lt x t) := by
  rintro r x t ⟨w,h⟩
  induction t with
  | Empty =>
    rw [insert]
    exact ⟨trivial,trivial,fun _ e => False.elim e, fun _ e => False.elim e⟩
  | Tree a y b ia ib =>
    obtain ⟨ha,hb,la,lb⟩ := h
    rw [insert]
    split
    · rw [is_bst,insert_set _ _ _ w]
      refine ⟨ia ha,hb,?_,lb⟩
      rintro z ((rfl|h)|h)
      · assumption
      · contradiction
      exact la _ h
    split
    · rw [is_bst,insert_set _ _ _ w]
      refine ⟨ha,ib hb,la,?_⟩
      rintro z ((rfl|h)|h)
      · assumption
      · contradiction
      exact lb _ h
    exact ⟨ha,hb,la,lb⟩

/- HOL4: ((a ⟶ a ⟶ BOOL) ⟶ a ⟶ UNBALANCEDSET_TREE_TYPE a ⟶ BOOL) member member_1_v -/
theorem member_1_v_thm (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL)) (Arrow a (Arrow (UNBALANCEDSET_TREE_TYPE a) BOOL))
      member member_1_v := by
  let T := UNBALANCEDSET_TREE_TYPE a
  let E := merge_env UnbalancedSet_env_0 init_env
  let body := match member_1_v with
    | .Recclosure _ [(_,_,.Fun _ (.Fun _ t))] _ => t
    | _ => ast.Var (Short (mlit "member_1"))
  let base := write (mlit "member_1") member_1_v E
  let run := fun (t : tree α) =>
    ∀ (c : α → α → Prop) (x : α) vc vx vt,
      Arrow a (Arrow a BOOL) c vc → a x vx → T t vt →
      ml_translator.Eval (write (mlit "v5") vt (write (mlit "v6") vx
        (write (mlit "v4") vc base))) body (BOOL (member c x t))
  have curry : ∀ (P : tree α → v → Prop),
      (∀ t c x vc vx vt, Arrow a (Arrow a BOOL) c vc → a x vx → P t vt →
        ml_translator.Eval (write (mlit "v5") vt (write (mlit "v6") vx
          (write (mlit "v4") vc base))) body (BOOL (member c x t))) →
      Arrow (Arrow a (Arrow a BOOL)) (Arrow a (Arrow P BOOL)) member member_1_v := by
    intro P h c vc hc rs po
    have e : ml_translator.Eval (write (mlit "v4") vc base)
        (ast.Fun (mlit "v6") (ast.Fun (mlit "v5") body))
        (Arrow a (Arrow P BOOL) (member c)) := by
      apply Eval_Fun
      intro vx x hx
      apply Eval_Fun
      intro vt t ht
      exact h t c x vc vx vt hc hx ht
    obtain ⟨w,m,p,hw,hv⟩ := e rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,member_1_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have lift : ∀ t, run t →
      Arrow (Arrow a (Arrow a BOOL)) (Arrow a (Arrow (ml_translator.Eq T t) BOOL)) member member_1_v := by
    intro t h
    apply curry
    rintro _ c x vc vx vt hc hx ⟨rfl,ht⟩
    exact h c x vc vx vt hc hx ht
  have h0 : nsLookup base.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 6 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  simp only [mlit] at h0 h1
  have ev : ∀ (n : mlstring) (x : v) e,
      ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
    intros; rw [Eval_Var_SIMP,if_pos rfl]
  apply curry
  intro t
  change run t
  induction t with
  | Empty =>
    intro c x vc vx vt hc hx ht
    unfold T at ht
    rw [UNBALANCEDSET_TREE_TYPE] at ht
    subst vt
    simp only [body,member_1_v]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    rw [member]
    exact Eval_Val_BOOL_F _
  | Tree l y r ihl ihr =>
    have left := lift l ihl
    have right := lift r ihr
    intro c x vc vx vt hc hx ht
    unfold T at ht
    rw [UNBALANCEDSET_TREE_TYPE] at ht
    obtain ⟨vl,vy,vr,rfl,hl,hy,hr⟩ := ht
    simp only [body,member_1_v]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    rw [member]
    apply Aux.M5PartA.ifBool (p := c x y)
    · apply Eval_Arrow a BOOL
      · apply Eval_Arrow a (Arrow a BOOL)
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · intro cond
      rw [if_pos cond]
      apply Eval_Arrow (ml_translator.Eq T l) BOOL
      apply Eval_Arrow a
      apply Eval_Arrow (Arrow a (Arrow a BOOL))
      · apply Eval_Var_Short _ _ left; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Eq; apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro h
    rw [if_neg h]
    apply Aux.M5PartA.ifBool (p := c y x)
    · apply Eval_Arrow a BOOL
      · apply Eval_Arrow a (Arrow a BOOL)
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · intro cond
      rw [if_pos cond]
      apply Eval_Arrow (ml_translator.Eq T r) BOOL
      apply Eval_Arrow a
      apply Eval_Arrow (Arrow a (Arrow a BOOL))
      · apply Eval_Var_Short _ _ right; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Eq; apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro h'
    rw [if_neg h']
    exact Eval_Val_BOOL_T _

/- HOL4: ((a ⟶ a ⟶ BOOL) ⟶ a ⟶ UNBALANCEDSET_TREE_TYPE a ⟶ UNBALANCEDSET_TREE_TYPE a) insert insert_v -/
theorem insert_v_thm (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL))
      (Arrow a (Arrow (UNBALANCEDSET_TREE_TYPE a) (UNBALANCEDSET_TREE_TYPE a)))
      insert insert_v := by
  let T := UNBALANCEDSET_TREE_TYPE a
  let E := merge_env UnbalancedSet_env_1 init_env
  let body := match insert_v with
    | .Recclosure _ [(_,_,.Fun _ (.Fun _ t))] _ => t
    | _ => ast.Var (Short (mlit "insert"))
  let base := write (mlit "insert") insert_v E
  let run := fun (t : tree α) =>
    ∀ (c : α → α → Prop) (x : α) vc vx vt,
      Arrow a (Arrow a BOOL) c vc → a x vx → T t vt →
      ml_translator.Eval (write (mlit "v5") vt (write (mlit "v6") vx
        (write (mlit "v4") vc base))) body (T (insert c x t))
  have curry : ∀ (P : tree α → v → Prop),
      (∀ t c x vc vx vt, Arrow a (Arrow a BOOL) c vc → a x vx → P t vt →
        ml_translator.Eval (write (mlit "v5") vt (write (mlit "v6") vx
          (write (mlit "v4") vc base))) body (T (insert c x t))) →
      Arrow (Arrow a (Arrow a BOOL)) (Arrow a (Arrow P T)) insert insert_v := by
    intro P h c vc hc rs po
    have e : ml_translator.Eval (write (mlit "v4") vc base)
        (ast.Fun (mlit "v6") (ast.Fun (mlit "v5") body))
        (Arrow a (Arrow P T) (insert c)) := by
      apply Eval_Fun
      intro vx x hx
      apply Eval_Fun
      intro vt t ht
      exact h t c x vc vx vt hc hx ht
    obtain ⟨w,m,p,hw,hv⟩ := e rs po
    refine ⟨_,_,m,p,w,?_,hw,hv⟩
    simp [base,E,body,insert_v,do_opapp,ALL_DISTINCT,MAP,find_recfun,write,build_rec_env,FOLDR]
  have lift : ∀ t, run t →
      Arrow (Arrow a (Arrow a BOOL)) (Arrow a (Arrow (ml_translator.Eq T t) T)) insert insert_v := by
    intro t h
    apply curry
    rintro _ c x vc vx vt hc hx ⟨rfl,ht⟩
    exact h c x vc vx vt hc hx ht
  have h0 : nsLookup base.c (Short (mlit "Empty")) = some (0,TypeStamp (mlit "Empty") 6 0) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have h1 : nsLookup base.c (Short (mlit "Tree")) = some (3,TypeStamp (mlit "Tree") 6 1) := by
    change nsLookup («namespace».Bind _ _) _ = _
    simp +decide [nsLookup,ALOOKUP,mlit]
  have treeEval : ∀ (e : sem_env v) l x r i j k, e.c = base.c →
      ml_translator.Eval e i (T l) → ml_translator.Eval e j (a x) → ml_translator.Eval e k (T r) →
      ml_translator.Eval e (ast.Con (some (Short (mlit "Tree"))) [i,j,k]) (T (Tree l x r)) := by
    intro e l x r i j k he hi hj hk
    apply Eval_Con _ _ _ [(T l,i),(a x,j),(T r,k)] (TypeStamp (mlit "Tree") 6 1)
    refine ⟨?_,⟨hi,hj,hk,trivial⟩,?_⟩
    · unfold lookup_cons; rw [he]; exact h1
    rintro (_|⟨u,_|⟨w,_|⟨z,_|os⟩⟩⟩) h <;> simp [LIST_REL] at h
    exact ⟨u,w,z,rfl,h⟩
  have emptyEval : ∀ e : sem_env v, e.c = base.c →
      ml_translator.Eval e (ast.Con (some (Short (mlit "Empty"))) []) (T Empty) := by
    intro e he
    apply Eval_Con _ _ _ [] (TypeStamp (mlit "Empty") 6 0)
    refine ⟨?_,trivial,?_⟩
    · unfold lookup_cons; rw [he]; exact h0
    intro vs g; cases vs <;> simp [T,LIST_REL,UNBALANCEDSET_TREE_TYPE] at g ⊢
  simp only [mlit] at h0 h1
  have ev : ∀ (n : mlstring) (x : v) e,
      ml_translator.Eval (write n x e) (ast.Var (Short n)) (fun y => y = x) := by
    intros; rw [Eval_Var_SIMP,if_pos rfl]
  apply curry
  intro t
  change run t
  induction t with
  | Empty =>
    intro c x vc vx vt hc hx ht
    unfold T at ht
    rw [UNBALANCEDSET_TREE_TYPE] at ht
    subst vt
    simp only [body,insert_v]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    rw [insert]
    apply treeEval
    · rfl
    · apply emptyEval; rfl
    · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply emptyEval; rfl
  | Tree l y r ihl ihr =>
    have left := lift l ihl
    have right := lift r ihr
    intro c x vc vx vt hc hx ht
    unfold T at ht
    rw [UNBALANCEDSET_TREE_TYPE] at ht
    obtain ⟨vl,vy,vr,rfl,hl,hy,hr⟩ := ht
    simp only [body,insert_v]
    apply Aux.M5PartA.matEval (ev _ _ _)
    rintro _ rfl s
    constructor
    · simp +decide [MAP,can_pmatch_all,pmatch,write,mlit,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    simp +decide [ALL_DISTINCT,MEM,mlit,evaluate.evaluate_match,pat_bindings,pats_bindings,pmatch,
      write,h0,h1,same_type,same_ctor,LENGTH,pmatch_list]
    refine ⟨_,_,?_,fun _ => rfl⟩
    rw [insert]
    apply Aux.M5PartA.ifBool (p := c x y)
    · apply Eval_Arrow a BOOL
      · apply Eval_Arrow a (Arrow a BOOL)
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · intro cond
      rw [if_pos cond]
      apply treeEval
      · rfl
      · apply Eval_Arrow (ml_translator.Eq T l) T
        apply Eval_Arrow a
        apply Eval_Arrow (Arrow a (Arrow a BOOL))
        · apply Eval_Var_Short _ _ left; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Eq; apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro h
    rw [if_neg h]
    apply Aux.M5PartA.ifBool (p := c y x)
    · apply Eval_Arrow a BOOL
      · apply Eval_Arrow a (Arrow a BOOL)
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · intro cond
      rw [if_pos cond]
      apply treeEval
      · rfl
      · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
      · apply Eval_Arrow (ml_translator.Eq T r) T
        apply Eval_Arrow a
        apply Eval_Arrow (Arrow a (Arrow a BOOL))
        · apply Eval_Var_Short _ _ right; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hc; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Var_Short _ _ hx; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
        · apply Eval_Eq; apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    intro h'
    rw [if_neg h']
    apply treeEval
    · rfl
    · apply Eval_Var_Short _ _ hl; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hy; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]
    · apply Eval_Var_Short _ _ hr; change nsLookup («namespace».Bind _ _) _ = _; simp +decide [nsLookup,ALOOKUP,mlit]

/- HOL4: UNBALANCEDSET_TREE_TYPE a empty empty_v -/
theorem empty_v_thm (a : α → v → Prop) : UNBALANCEDSET_TREE_TYPE a empty empty_v := by
  rfl

end UnbalancedSet

