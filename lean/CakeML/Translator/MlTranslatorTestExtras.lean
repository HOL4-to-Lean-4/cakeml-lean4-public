import CakeML.Translator.MlTranslatorTest

noncomputable section
namespace ml_translator_test
open HOL

/- HOL4: Datatype:
  tyAST = tyOp string (tyAST list)
        | tyVar string
        | tyTup (tyAST list) -/
def tyAST_CONS : (string × List tyAST) ⊕ string ⊕ List tyAST → tyAST :=
  Classical.choice ⟨fun _ => .tyTup []⟩

/- HOL4: Datatype:
  patAST = patVar string
         | patApp string (patAST list)
         | patTup (patAST list)
         | patLit litAST
         | patUScore -/
def patAST_CONS : string ⊕ (string × List patAST) ⊕ List patAST ⊕ litAST ⊕ Unit → patAST :=
  Classical.choice ⟨fun _ => .patUScore⟩

/- HOL4: Datatype:
  rose_tree = RoseLeaf num | RoseNode num (rose_tree list) -/
def rose_tree_CONS : Nat ⊕ (Nat × List rose_tree) → rose_tree :=
  Classical.choice ⟨fun _ => .RoseLeaf 0⟩

/- HOL4: Datatype:
  list_data = LeafData num | ListData (list_data list) -/
def list_data_CONS : Nat ⊕ List list_data → list_data :=
  Classical.choice ⟨fun _ => .LeafData 0⟩

/- HOL4: Datatype:
  pexp = PLit num | PCon (num option) (pexp list) | PMat pexp ((num # pexp) list) -/
def pexp_CONS : Nat ⊕ (Option Nat × List pexp) ⊕ (pexp × List (Nat × pexp)) → pexp :=
  Classical.choice ⟨fun _ => .PLit 0⟩

/- HOL4: (∀a. foo_ABS (foo_REP a) = a) ∧ ∀r. (λx. T) r ⇔ foo_REP (foo_ABS r) = r -/
structure Aux.FooIso where
  abs : Nat × Nat × Prop × Prop × Prop → fooRec
  rep : fooRec → Nat × Nat × Prop × Prop × Prop
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y

def Aux.fooIso : Aux.FooIso :=
  Classical.choice ⟨{
    abs := fun (a,b,c,d,e) => ⟨a,b,c,d,e⟩
    rep := fun x => (x.next_loc,x.start,x.do_mti,x.do_known,x.do_call)
    left := fun _ => rfl
    right := fun _ => rfl
  }⟩

/- HOL4: (∀a. foo_ABS (foo_REP a) = a) ∧ ∀r. (λx. T) r ⇔ foo_REP (foo_ABS r) = r -/
def foo_ABS := Aux.fooIso.abs
/- HOL4: (∀a. foo_ABS (foo_REP a) = a) ∧ ∀r. (λx. T) r ⇔ foo_REP (foo_ABS r) = r -/
def foo_REP := Aux.fooIso.rep
/- HOL4: foo_CONS = foo_ABS -/
def foo_CONS := foo_ABS

/- HOL4: ∀f af. tMAP f (t_CONS af) = t_CONS (SUM_MAP I (SUM_MAP f (tMAP f ## tMAP f)) af) -/
/- HOL4: ∀af.
    tSET (t_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG (S ($UNION ∘ BIMG $= ∘ setL) (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setR)) ∘ setR)
      af ∪
    BIGUNION
      (IMAGE tSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setR)) ∘
             setR) af)) -/
structure Aux.TLayer where
  pack : {α : Type} → Nat ⊕ α ⊕ (t α × t α) → t α
  natural : ∀ {α β : Type} (f : α → β) x, tMAP f (pack x) =
    pack (Sum.map id (Sum.map f (Prod.map (tMAP f) (tMAP f))) x)
  support : ∀ {α : Type} (x : Nat ⊕ α ⊕ (t α × t α)), tSET (pack x) =
    match x with
    | .inl _ => EMPTY
    | .inr (.inl a) => INSERT a EMPTY
    | .inr (.inr (l,r)) => UNION (tSET l) (tSET r)

def Aux.tLayer : Aux.TLayer :=
  Classical.choice ⟨{
    pack := fun x => match x with
      | .inl n => .V n
      | .inr (.inl a) => .F a
      | .inr (.inr (l,r)) => .D l r
    natural := by
      intro α β f x
      rcases x with n | a | ⟨l,r⟩ <;> simp [tMAP, Sum.map, Prod.map]
    support := by
      intro α x
      rcases x with n | a | ⟨l,r⟩ <;> simp [tSET]
  }⟩
/- HOL4: ∀f af. tMAP f (t_CONS af) = t_CONS (SUM_MAP I (SUM_MAP f (tMAP f ## tMAP f)) af) -/
def t_CONS {α : Type} := @Aux.tLayer.pack α

/- HOL4: Datatype:
  tt = AA1
     | BB1 tt
     | CC1 (tt option)
     | DD1 (tt list)
     | EE1 (tt # tt) -/
def tt_CONS : Unit ⊕ tt ⊕ Option tt ⊕ List tt ⊕ (tt × tt) → tt :=
  Classical.choice ⟨fun _ => .AA1⟩

/- HOL4: Datatype:
  a_type = AT_Nil | AT_Rec (a_type list) ((a_type # num) list) -/
def a_type_CONS : Unit ⊕ (List a_type × List (a_type × Nat)) → a_type :=
  Classical.choice ⟨fun _ => .AT_Nil⟩

/- HOL4: Datatype:
  a_b_type = ABT_Nil
  | ABT_Rec (bool list) ((a_b_type # num) list) -/
def a_b_type_CONS : Unit ⊕ (List Prop × List (a_b_type × Nat)) → a_b_type :=
  Classical.choice ⟨fun _ => .ABT_Nil⟩

/- HOL4: ∀f1 f2 af.
    a_c_typeMAP f1 f2 (a_c_type_CONS af) =
    a_c_type_CONS (SUM_MAP I (SUM_MAP f1 (SUM_MAP f2 (MAP (a_c_typeMAP f1 f2 ## I)))) af) -/
/- HOL4: ∀af.
    a_c_typeSET1 (a_c_type_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG
         (S ($UNION ∘ BIMG $= ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (K ∅) ∘ setL)
                  (BIMG (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ set) ∘ setR)) ∘ setR)) ∘ setR)
      af ∪
    BIGUNION
      (IMAGE a_c_typeSET1
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (K ∅) ∘ setL)
                  (BIMG
                     (S ($UNION ∘ BIMG (K ∅) ∘ setL)
                        (BIMG (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ set) ∘ setR)) ∘ setR)) ∘
             setR) af)) -/
/- HOL4: ∀af.
    a_c_typeSET2 (a_c_type_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG $= ∘ setL)
                  (BIMG (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ set) ∘ setR)) ∘ setR)) ∘ setR)
      af ∪
    BIGUNION
      (IMAGE a_c_typeSET2
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (K ∅) ∘ setL)
                  (BIMG
                     (S ($UNION ∘ BIMG (K ∅) ∘ setL)
                        (BIMG (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ set) ∘ setR)) ∘ setR)) ∘
             setR) af)) -/
structure Aux.ACLayer where
  pack : {α β : Type} → Unit ⊕ α ⊕ β ⊕ List (a_c_type α β × Nat) → a_c_type α β
  natural : ∀ {α β γ δ : Type} (f : α → γ) (g : β → δ) x, a_c_typeMAP f g (pack x) =
    pack (Sum.map id (Sum.map f (Sum.map g (List.map (Prod.map (a_c_typeMAP f g) id)))) x)
  first : ∀ {α β : Type} (x : Unit ⊕ α ⊕ β ⊕ List (a_c_type α β × Nat)), a_c_typeSET1 (pack x) =
    match x with
    | .inr (.inl a) => INSERT a EMPTY
    | .inr (.inr (.inr ps)) => fun a => ∃ p : {u // u ∈ ps}, a_c_typeSET1 p.val.1 a
    | _ => EMPTY
  second : ∀ {α β : Type} (x : Unit ⊕ α ⊕ β ⊕ List (a_c_type α β × Nat)), a_c_typeSET2 (pack x) =
    match x with
    | .inr (.inr (.inl b)) => INSERT b EMPTY
    | .inr (.inr (.inr ps)) => fun b => ∃ p : {u // u ∈ ps}, a_c_typeSET2 p.val.1 b
    | _ => EMPTY

def Aux.acLayer : Aux.ACLayer :=
  Classical.choice ⟨{
    pack := fun x => match x with
      | .inl _ => .ACT_Nil
      | .inr (.inl a) => .ACT_One a
      | .inr (.inr (.inl b)) => .ACT_Two b
      | .inr (.inr (.inr ps)) => .ACT_Rec ps
    natural := by
      intro α β γ δ f g x
      rcases x with u | a | b | ps <;> simp [a_c_typeMAP, Sum.map, Prod.map]
    first := by
      intro α β x
      rcases x with u | a | b | ps <;> simp [a_c_typeSET1]
    second := by
      intro α β x
      rcases x with u | a | b | ps <;> simp [a_c_typeSET2]
  }⟩
/- HOL4: ∀f1 f2 af.
    a_c_typeMAP f1 f2 (a_c_type_CONS af) =
    a_c_type_CONS (SUM_MAP I (SUM_MAP f1 (SUM_MAP f2 (MAP (a_c_typeMAP f1 f2 ## I)))) af) -/
def a_c_type_CONS {α β : Type} := @Aux.acLayer.pack α β

end ml_translator_test
