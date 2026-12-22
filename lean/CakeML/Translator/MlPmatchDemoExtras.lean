import CakeML.Translator.MlPmatchDemo

noncomputable section
namespace ml_pmatch_demo
open mlstring HOL

/- HOL4: ∀f af.
    treeMAP f (tree_CONS af) =
    tree_CONS (SUM_MAP I (SUM_MAP (treeMAP f ## f ## treeMAP f) (treeMAP f ## f ## treeMAP f)) af) -/
/- HOL4: ∀af.
    treeSET (tree_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG
         (S
            ($UNION ∘
             BIMG
               (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setSND)) ∘
             setL)
            (BIMG
               (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setSND)) ∘
             setR)) ∘ setR) af ∪
    BIGUNION
      (IMAGE treeSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S
                  ($UNION ∘
                   BIMG
                     (S ($UNION ∘ BIMG $= ∘ setFST)
                        (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘ setL)
                  (BIMG
                     (S ($UNION ∘ BIMG $= ∘ setFST)
                        (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘ setR)) ∘ setR) af)) -/
structure Aux.TreeLayer where
  pack : {α : Type} → Unit ⊕ (tree α × α × tree α) ⊕ (tree α × α × tree α) → tree α
  natural : ∀ {α β : Type} (f : α → β) x,
    treeMAP f (pack x) = pack (Sum.map id
      (Sum.map (Prod.map (treeMAP f) (Prod.map f (treeMAP f)))
        (Prod.map (treeMAP f) (Prod.map f (treeMAP f)))) x)
  support : ∀ {α : Type} (x : Unit ⊕ (tree α × α × tree α) ⊕ (tree α × α × tree α)),
    treeSET (pack x) = match x with
      | .inl _ => EMPTY
      | .inr (.inl (l,a,r)) | .inr (.inr (l,a,r)) => INSERT a (UNION (treeSET l) (treeSET r))

def Aux.treeLayer : Aux.TreeLayer :=
  Classical.choice ⟨{
    pack := fun x => match x with
      | .inl _ => .Empty
      | .inr (.inl (l,a,r)) => .Red l a r
      | .inr (.inr (l,a,r)) => .Black l a r
    natural := by
      intro α β f x
      rcases x with _ | ⟨l,a,r⟩ | ⟨l,a,r⟩ <;> simp [treeMAP, Sum.map, Prod.map]
    support := by
      intro α x
      rcases x with _ | ⟨l,a,r⟩ | ⟨l,a,r⟩ <;> simp [treeSET]
  }⟩

/- HOL4: ∀f af.
    treeMAP f (tree_CONS af) =
    tree_CONS (SUM_MAP I (SUM_MAP (treeMAP f ## f ## treeMAP f) (treeMAP f ## f ## treeMAP f)) af) -/
def tree_CONS {α : Type} := @Aux.treeLayer.pack α

/- HOL4: Datatype:
  exp = Var num
      | If exp exp exp
      | Let (exp list) exp
      | Raise exp
      | Handle exp exp
      | Tick exp
      | Call num (num option) (exp list)
      | Op num (exp list) -/
def exp_CONS : Nat ⊕ (exp × exp × exp) ⊕ (List exp × exp) ⊕ exp ⊕ (exp × exp) ⊕ exp ⊕
    (Nat × Option Nat × List exp) ⊕ (Nat × List exp) → exp :=
  Classical.choice ⟨fun _ => .Var 0⟩

/- HOL4: Datatype:
  type
  = Tyvar mlstring
  | Tyapp mlstring (type list) -/
def type_CONS : mlstring ⊕ (mlstring × List type) → type :=
  Classical.choice ⟨fun _ => .Tyvar (implode [])⟩

/- HOL4: Datatype:
  term
  = Vart mlstring type
  | Const mlstring type
  | Comb term term
  | Abs term term -/
def term_CONS : (mlstring × type) ⊕ (mlstring × type) ⊕ (term × term) ⊕ (term × term) → term :=
  Classical.choice ⟨fun _ => .Vart (implode []) (.Tyvar (implode []))⟩

end ml_pmatch_demo
