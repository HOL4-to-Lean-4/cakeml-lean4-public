import CakeML.Translator.MlTranslatorTestExtras

noncomputable section
open Classical
namespace ml_translator_test
open HOL

variable {α β γ δ : Type}

namespace Aux
structure Iso (X Y : Type) where
  abs : Y → X
  rep : X → Y
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y

def iso {X Y : Type} (p : Iso X Y) : Iso X Y := Classical.choice ⟨p⟩
end Aux

/- HOL4: ∃rep.
    TYPE_DEFINITION
      (bnfIALG
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL) (BIMG (K ∅) ∘ setR)) ∘
             setR)) (λf. induction_aux_raw_fcarrier_ABS ∘ (λf. SUM_MAP I (SUM_MAP (f ## f) I)) f)
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL) (BIMG (K ∅) ∘ setR)) ∘
             setR) ∘ induction_aux_raw_fcarrier_REP)) rep -/
inductive induction_aux_raw (α : Type) where
  | tip
  | branch (l r : induction_aux_raw α)
  | leaf (x : α)

/- HOL4: induction_aux_raw_CONS =
  bnfNCONS (λf. SUM_MAP I (SUM_MAP (f ## f) I))
    (bnfICONS (λf. induction_aux_raw_fcarrier_ABS ∘ (λf. SUM_MAP I (SUM_MAP (f ## f) I)) f)
       (S ($UNION ∘ BIMG (K ∅) ∘ setL)
          (BIMG (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL) (BIMG (K ∅) ∘ setR)) ∘ setR) ∘
        induction_aux_raw_fcarrier_REP)) induction_aux_raw_REP induction_aux_raw_ABS -/
def induction_aux_raw_CONS :
    Unit ⊕ (induction_aux_raw α × induction_aux_raw α) ⊕ α → induction_aux_raw α
  | .inl _ => .tip
  | .inr (.inl (l,r)) => .branch l r
  | .inr (.inr a) => .leaf a

/- HOL4: ∀f af.
    induction_aux_rawMAP f (induction_aux_raw_CONS af) =
    induction_aux_raw_CONS (SUM_MAP I (SUM_MAP (induction_aux_rawMAP f ## induction_aux_rawMAP f) f) af) -/
def induction_aux_rawMAP (f : α → β) : induction_aux_raw α → induction_aux_raw β
  | .tip => .tip
  | .branch l r => .branch (induction_aux_rawMAP f l) (induction_aux_rawMAP f r)
  | .leaf x => .leaf (f x)

/- HOL4: ∀af.
    induction_aux_rawSET (induction_aux_raw_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setL) (BIMG $= ∘ setR)) ∘ setR)
      af ∪
    BIGUNION
      (IMAGE induction_aux_rawSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL) (BIMG (K ∅) ∘ setR)) ∘
             setR) af)) -/
def induction_aux_rawSET : induction_aux_raw α → set α
  | .tip => EMPTY
  | .branch l r => UNION (induction_aux_rawSET l) (induction_aux_rawSET r)
  | .leaf x => INSERT x EMPTY

/- HOL4: induction_aux_rawREL =
  (λR x y.
     ∃z. (∀p. p ∈ induction_aux_rawSET z ⇒ R (FST p) (SND p)) ∧ induction_aux_rawMAP FST z = x ∧
         induction_aux_rawMAP SND z = y) -/
def induction_aux_rawREL (R : α → β → Prop) (x : induction_aux_raw α) (y : induction_aux_raw β) :=
  ∃ z, (∀ p ∈ induction_aux_rawSET z, R p.1 p.2) ∧ induction_aux_rawMAP Prod.fst z = x ∧
    induction_aux_rawMAP Prod.snd z = y

/- HOL4: ∃rep.
    TYPE_DEFINITION
      (bnfIALG
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
                  (BIMG (BIMG (BIMG $= ∘ induction_aux_rawSET) ∘ optSET) ∘ setR)) ∘ setR))
         (λf.
            induction_tree_raw_fcarrier_ABS ∘ (λf. SUM_MAP I (SUM_MAP (f ## f) (OPTION_MAP (induction_aux_rawMAP f)))) f)
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
                  (BIMG (BIMG (BIMG $= ∘ induction_aux_rawSET) ∘ optSET) ∘ setR)) ∘ setR) ∘
          induction_tree_raw_fcarrier_REP)) rep -/
structure induction_tree_raw (α : Type) where
  val : induction_tree α

/- HOL4: ∀f af.
    induction_tree_rawMAP f (induction_tree_raw_CONS af) =
    induction_tree_raw_CONS
      (SUM_MAP f
         (SUM_MAP (induction_tree_rawMAP f ## induction_tree_rawMAP f)
            (OPTION_MAP (induction_aux_rawMAP (induction_tree_rawMAP f)))) af) -/
def induction_tree_rawMAP (f : α → β) (x : induction_tree_raw α) : induction_tree_raw β :=
  ⟨induction_treeMAP f x.val⟩

/- HOL4: ∀af.
    induction_tree_rawSET (induction_tree_raw_CONS af) =
    S ($UNION ∘ BIMG $= ∘ setL)
      (BIMG
         (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setL)
            (BIMG (BIMG (BIMG (K ∅) ∘ induction_aux_rawSET) ∘ optSET) ∘ setR)) ∘ setR) af ∪
    BIGUNION
      (IMAGE induction_tree_rawSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
                  (BIMG (BIMG (BIMG $= ∘ induction_aux_rawSET) ∘ optSET) ∘ setR)) ∘ setR) af)) -/
def induction_tree_rawSET (x : induction_tree_raw α) := induction_treeSET x.val

/- HOL4: induction_tree_rawREL =
  (λR x y.
     ∃z. (∀p. p ∈ induction_tree_rawSET z ⇒ R (FST p) (SND p)) ∧ induction_tree_rawMAP FST z = x ∧
         induction_tree_rawMAP SND z = y) -/
def induction_tree_rawREL (R : α → β → Prop) (x : induction_tree_raw α) (y : induction_tree_raw β) :=
  ∃ z, (∀ p ∈ induction_tree_rawSET z, R p.1 p.2) ∧ induction_tree_rawMAP Prod.fst z = x ∧
    induction_tree_rawMAP Prod.snd z = y

namespace Aux
def unroll : induction_aux α → induction_aux_raw (induction_tree_raw α)
  | .IndAuxTip => .tip
  | .IndAuxBranch l r => .branch (unroll l) (unroll r)
  | .IndAux x => .leaf ⟨x⟩

def roll : induction_aux_raw (induction_tree_raw α) → induction_aux α
  | .tip => .IndAuxTip
  | .branch l r => .IndAuxBranch (roll l) (roll r)
  | .leaf x => .IndAux x.val
end Aux

/- HOL4: induction_tree_raw_CONS =
  bnfNCONS (λf. SUM_MAP I (SUM_MAP (f ## f) (OPTION_MAP (induction_aux_rawMAP f))))
    (bnfICONS
       (λf. induction_tree_raw_fcarrier_ABS ∘ (λf. SUM_MAP I (SUM_MAP (f ## f) (OPTION_MAP (induction_aux_rawMAP f)))) f)
       (S ($UNION ∘ BIMG (K ∅) ∘ setL)
          (BIMG
             (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
                (BIMG (BIMG (BIMG $= ∘ induction_aux_rawSET) ∘ optSET) ∘ setR)) ∘ setR) ∘
        induction_tree_raw_fcarrier_REP)) induction_tree_raw_REP induction_tree_raw_ABS -/
def induction_tree_raw_CONS :
    α ⊕ (induction_tree_raw α × induction_tree_raw α) ⊕
      Option (induction_aux_raw (induction_tree_raw α)) → induction_tree_raw α
  | .inl x => ⟨.IndTip x⟩
  | .inr (.inl (l,r)) => ⟨.IndBranch l.val r.val⟩
  | .inr (.inr t) => ⟨.IndLink (t.map Aux.roll)⟩

/- HOL4: (∀a. induction_tree_ABS (induction_tree_REP a) = a) ∧ ∀r. (λx. T) r ⇔ induction_tree_REP (induction_tree_ABS r) = r -/
/- HOL4: (∀a. induction_aux_ABS (induction_aux_REP a) = a) ∧ ∀r. (λx. T) r ⇔ induction_aux_REP (induction_aux_ABS r) = r -/
/- HOL4: (∀f a0. induction_treeMAP f (IndTip a0) = IndTip (f a0)) ∧
  (∀f a0 a1. induction_treeMAP f (IndBranch a0 a1) = IndBranch (induction_treeMAP f a0) (induction_treeMAP f a1)) ∧
  ∀f a0.
    induction_treeMAP f (IndLink a0) =
    induction_tree_ABS
      (induction_tree_raw_CONS
         (INR (INR (OPTION_MAP (induction_aux_rawMAP (induction_tree_rawMAP f)) (OPTION_MAP induction_aux_REP a0))))) -/
/- HOL4: (∀f. induction_auxMAP f IndAuxTip = IndAuxTip) ∧
  (∀f a0 a1. induction_auxMAP f (IndAuxBranch a0 a1) = IndAuxBranch (induction_auxMAP f a0) (induction_auxMAP f a1)) ∧
  ∀f a0. induction_auxMAP f (IndAux a0) = IndAux (induction_treeMAP f a0) -/
/- HOL4: (∀a0. induction_treeSET (IndTip a0) = {a0}) ∧
  (∀a0 a1. induction_treeSET (IndBranch a0 a1) = induction_treeSET a0 ∪ induction_treeSET a1) ∧
  ∀a0. induction_treeSET (IndLink a0) = (BIMG induction_auxSET ∘ optSET) a0 -/
/- HOL4: induction_auxSET IndAuxTip = ∅ ∧
  (∀a0 a1. induction_auxSET (IndAuxBranch a0 a1) = induction_auxSET a0 ∪ induction_auxSET a1) ∧
  ∀a0. induction_auxSET (IndAux a0) = induction_treeSET a0 -/
structure Aux.InductionPresentation where
  trees : {A : Type} → Aux.Iso (induction_tree A) (induction_tree A)
  links : {A : Type} → Aux.Iso (induction_aux A) (induction_aux A)
  tmap : ∀ {A B : Type} (f : A → B) x,
    trees.rep (induction_treeMAP f x) = induction_treeMAP f (trees.rep x)
  amap : ∀ {A B : Type} (f : A → B) x,
    links.rep (induction_auxMAP f x) = induction_auxMAP f (links.rep x)
  tset : ∀ {A : Type} (x : induction_tree A), induction_treeSET (trees.rep x) = induction_treeSET x
  aset : ∀ {A : Type} (x : induction_aux A), induction_auxSET (links.rep x) = induction_auxSET x
  link : ∀ {A : Type} (x : Option (induction_aux A)),
    trees.rep (.IndLink x) = .IndLink (x.map links.rep)

def Aux.presentation : Aux.InductionPresentation :=
  Classical.choice ⟨{
    trees := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
    links := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
    tmap := fun _ _ => rfl
    amap := fun _ _ => rfl
    tset := fun _ => rfl
    aset := fun _ => rfl
    link := by intro A x; cases x <;> rfl
  }⟩

/- HOL4: (∀a. induction_tree_ABS (induction_tree_REP a) = a) ∧ ∀r. (λx. T) r ⇔ induction_tree_REP (induction_tree_ABS r) = r -/
def induction_tree_ABS (x : induction_tree_raw α) := Aux.presentation.trees.abs x.val
/- HOL4: (∀a. induction_tree_ABS (induction_tree_REP a) = a) ∧ ∀r. (λx. T) r ⇔ induction_tree_REP (induction_tree_ABS r) = r -/
def induction_tree_REP (x : induction_tree α) : induction_tree_raw α :=
  ⟨Aux.presentation.trees.rep x⟩
/- HOL4: (∀a. induction_aux_ABS (induction_aux_REP a) = a) ∧ ∀r. (λx. T) r ⇔ induction_aux_REP (induction_aux_ABS r) = r -/
def induction_aux_ABS (x : induction_aux_raw (induction_tree_raw α)) :=
  Aux.presentation.links.abs (Aux.roll x)
/- HOL4: (∀a. induction_aux_ABS (induction_aux_REP a) = a) ∧ ∀r. (λx. T) r ⇔ induction_aux_REP (induction_aux_ABS r) = r -/
def induction_aux_REP (x : induction_aux α) := Aux.unroll (Aux.presentation.links.rep x)

/- HOL4: induction_tree_CONS =
  induction_tree_ABS ∘ induction_tree_raw_CONS ∘
  SUM_MAP I (SUM_MAP (induction_tree_REP ## induction_tree_REP) (OPTION_MAP induction_aux_REP)) -/
def induction_tree_CONS := @induction_tree_ABS α ∘ induction_tree_raw_CONS ∘
  Sum.map id (Sum.map (Prod.map induction_tree_REP induction_tree_REP) (Option.map induction_aux_REP))

/- HOL4: induction_aux_CONS =
  induction_aux_ABS ∘ induction_aux_raw_CONS ∘
  SUM_MAP I (SUM_MAP (induction_aux_REP ## induction_aux_REP) induction_tree_REP) -/
def induction_aux_CONS := @induction_aux_ABS α ∘ induction_aux_raw_CONS ∘
  Sum.map id (Sum.map (Prod.map induction_aux_REP induction_aux_REP) induction_tree_REP)

/- HOL4: ∃rep. TYPE_DEFINITION (λx. T) rep -/
structure b_ty_raw (α : Type) where
  val : Unit ⊕ α

/- HOL4: (∀a. b_ty_raw_ABS (b_ty_raw_REP a) = a) ∧ ∀r. (λx. T) r ⇔ b_ty_raw_REP (b_ty_raw_ABS r) = r -/
def Aux.b_ty_rawIso : Aux.Iso (b_ty_raw α) (Unit ⊕ α) :=
  Aux.iso ⟨b_ty_raw.mk, b_ty_raw.val, fun _ => rfl, fun _ => rfl⟩

/- HOL4: (∀a. b_ty_raw_ABS (b_ty_raw_REP a) = a) ∧ ∀r. (λx. T) r ⇔ b_ty_raw_REP (b_ty_raw_ABS r) = r -/
def b_ty_raw_ABS := (@Aux.b_ty_rawIso α).abs
/- HOL4: (∀a. b_ty_raw_ABS (b_ty_raw_REP a) = a) ∧ ∀r. (λx. T) r ⇔ b_ty_raw_REP (b_ty_raw_ABS r) = r -/
def b_ty_raw_REP := (@Aux.b_ty_rawIso α).rep
/- HOL4: b_ty_raw_CONS = b_ty_raw_ABS -/
def b_ty_raw_CONS := @b_ty_raw_ABS α

/- HOL4: ∀f. b_ty_rawMAP f = b_ty_raw_ABS ∘ SUM_MAP I f ∘ b_ty_raw_REP -/
def b_ty_rawMAP (f : α → β) :=
  b_ty_raw_ABS ∘ Sum.map id f ∘ b_ty_raw_REP

/- HOL4: b_ty_rawSET = S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG $= ∘ setR) ∘ b_ty_raw_REP -/
def b_ty_rawSET (u : b_ty_raw α) : set α :=
  match b_ty_raw_REP u with
  | .inr x => INSERT x EMPTY
  | _ => EMPTY

/- HOL4: b_ty_rawREL =
  (λR x y. ∃z. (∀p. p ∈ b_ty_rawSET z ⇒ R (FST p) (SND p)) ∧ b_ty_rawMAP FST z = x ∧ b_ty_rawMAP SND z = y) -/
def b_ty_rawREL (R : α → β → Prop)
    (x : b_ty_raw α) (y : b_ty_raw β) :=
  ∃ z, (∀ p ∈ b_ty_rawSET z, R p.1 p.2) ∧
    b_ty_rawMAP Prod.fst z = x ∧ b_ty_rawMAP Prod.snd z = y

/- HOL4: ∃rep. TYPE_DEFINITION (λx. T) rep -/
structure expdecAST_raw (α : Type) where
  val : (string × tyAST) ⊕ (patAST × α) ⊕ (string × List patAST × α)

/- HOL4: (∀a. expdecAST_raw_ABS (expdecAST_raw_REP a) = a) ∧ ∀r. (λx. T) r ⇔ expdecAST_raw_REP (expdecAST_raw_ABS r) = r -/
def Aux.expdecAST_rawIso : Aux.Iso (expdecAST_raw α) ((string × tyAST) ⊕ (patAST × α) ⊕ (string × List patAST × α)) :=
  Aux.iso ⟨expdecAST_raw.mk, expdecAST_raw.val, fun _ => rfl, fun _ => rfl⟩

/- HOL4: (∀a. expdecAST_raw_ABS (expdecAST_raw_REP a) = a) ∧ ∀r. (λx. T) r ⇔ expdecAST_raw_REP (expdecAST_raw_ABS r) = r -/
def expdecAST_raw_ABS := (@Aux.expdecAST_rawIso α).abs
/- HOL4: (∀a. expdecAST_raw_ABS (expdecAST_raw_REP a) = a) ∧ ∀r. (λx. T) r ⇔ expdecAST_raw_REP (expdecAST_raw_ABS r) = r -/
def expdecAST_raw_REP := (@Aux.expdecAST_rawIso α).rep
/- HOL4: expdecAST_raw_CONS = expdecAST_raw_ABS -/
def expdecAST_raw_CONS := @expdecAST_raw_ABS α

/- HOL4: ∀f. expdecAST_rawMAP f = expdecAST_raw_ABS ∘ SUM_MAP I (SUM_MAP (I ## f) (I ## I ## f)) ∘ expdecAST_raw_REP -/
def expdecAST_rawMAP (f : α → β) :=
  expdecAST_raw_ABS ∘ Sum.map id (Sum.map (Prod.map id f) (Prod.map id (Prod.map id f))) ∘ expdecAST_raw_REP

/- HOL4: expdecAST_rawSET =
  S ($UNION ∘ BIMG (K ∅) ∘ setL)
    (BIMG
       (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
          (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘
           setR)) ∘ setR) ∘ expdecAST_raw_REP -/
def expdecAST_rawSET (u : expdecAST_raw α) : set α :=
  match expdecAST_raw_REP u with
  | .inr (.inl (_,x)) | .inr (.inr (_,_,x)) => INSERT x EMPTY
  | _ => EMPTY

/- HOL4: expdecAST_rawREL =
  (λR x y.
     ∃z. (∀p. p ∈ expdecAST_rawSET z ⇒ R (FST p) (SND p)) ∧ expdecAST_rawMAP FST z = x ∧ expdecAST_rawMAP SND z = y) -/
def expdecAST_rawREL (R : α → β → Prop)
    (x : expdecAST_raw α) (y : expdecAST_raw β) :=
  ∃ z, (∀ p ∈ expdecAST_rawSET z, R p.1 p.2) ∧
    expdecAST_rawMAP Prod.fst z = x ∧ expdecAST_rawMAP Prod.snd z = y

/- HOL4: ∃rep. TYPE_DEFINITION (λx. T) rep -/
structure expdostmtAST_raw (α β : Type) where
  val : α ⊕ (patAST × α) ⊕ List β

/- HOL4: (∀a. expdostmtAST_raw_ABS (expdostmtAST_raw_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ expdostmtAST_raw_REP (expdostmtAST_raw_ABS r) = r -/
def Aux.expdostmtAST_rawIso : Aux.Iso (expdostmtAST_raw α β) (α ⊕ (patAST × α) ⊕ List β) :=
  Aux.iso ⟨expdostmtAST_raw.mk, expdostmtAST_raw.val, fun _ => rfl, fun _ => rfl⟩

/- HOL4: (∀a. expdostmtAST_raw_ABS (expdostmtAST_raw_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ expdostmtAST_raw_REP (expdostmtAST_raw_ABS r) = r -/
def expdostmtAST_raw_ABS := (@Aux.expdostmtAST_rawIso α β).abs
/- HOL4: (∀a. expdostmtAST_raw_ABS (expdostmtAST_raw_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ expdostmtAST_raw_REP (expdostmtAST_raw_ABS r) = r -/
def expdostmtAST_raw_REP := (@Aux.expdostmtAST_rawIso α β).rep
/- HOL4: expdostmtAST_raw_CONS = expdostmtAST_raw_ABS -/
def expdostmtAST_raw_CONS := @expdostmtAST_raw_ABS α β

/- HOL4: ∀f1 f2.
    expdostmtAST_rawMAP f1 f2 = expdostmtAST_raw_ABS ∘ SUM_MAP f1 (SUM_MAP (I ## f1) (MAP f2)) ∘ expdostmtAST_raw_REP -/
def expdostmtAST_rawMAP (f : α → γ) (g : β → δ) :=
  expdostmtAST_raw_ABS ∘ Sum.map f (Sum.map (Prod.map id f) (List.map g)) ∘ expdostmtAST_raw_REP

/- HOL4: expdostmtAST_rawSET1 =
  S ($UNION ∘ BIMG $= ∘ setL)
    (BIMG
       (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL) (BIMG (BIMG (K ∅) ∘ set) ∘ setR)) ∘
     setR) ∘ expdostmtAST_raw_REP -/
def expdostmtAST_rawSET1 (u : expdostmtAST_raw α β) : set α :=
  match expdostmtAST_raw_REP u with
  | .inl x | .inr (.inl (_,x)) => INSERT x EMPTY
  | _ => EMPTY

/- HOL4: expdostmtAST_rawSET2 =
  S ($UNION ∘ BIMG (K ∅) ∘ setL)
    (BIMG
       (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setL) (BIMG (BIMG $= ∘ set) ∘ setR)) ∘
     setR) ∘ expdostmtAST_raw_REP -/
def expdostmtAST_rawSET2 (u : expdostmtAST_raw α β) : set β :=
  match expdostmtAST_raw_REP u with
  | .inr (.inr xs) => fun x => x ∈ xs
  | _ => EMPTY

/- HOL4: expdostmtAST_rawREL =
  (λR1 R2 x y.
     ∃z. (∀p. p ∈ expdostmtAST_rawSET1 z ⇒ R1 (FST p) (SND p)) ∧ (∀p. p ∈ expdostmtAST_rawSET2 z ⇒ R2 (FST p) (SND p)) ∧
         expdostmtAST_rawMAP FST FST z = x ∧ expdostmtAST_rawMAP SND SND z = y) -/
def expdostmtAST_rawREL (R : α → γ → Prop) (S : β → δ → Prop)
    (x : expdostmtAST_raw α β) (y : expdostmtAST_raw γ δ) :=
  ∃ z, (∀ p ∈ expdostmtAST_rawSET1 z, R p.1 p.2) ∧
    (∀ p ∈ expdostmtAST_rawSET2 z, S p.1 p.2) ∧
    expdostmtAST_rawMAP Prod.fst Prod.fst z = x ∧ expdostmtAST_rawMAP Prod.snd Prod.snd z = y

/- HOL4: ∃rep.
    TYPE_DEFINITION
      (bnfIALG (S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG (BIMG (BIMG $= ∘ b_ty_rawSET) ∘ set) ∘ setR))
         (λf. a_ty_raw_fcarrier_ABS ∘ (λf. SUM_MAP I (MAP (b_ty_rawMAP f))) f)
         (S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG (BIMG (BIMG $= ∘ b_ty_rawSET) ∘ set) ∘ setR) ∘ a_ty_raw_fcarrier_REP))
      rep -/
structure a_ty_raw where
  val : a_ty

/- HOL4: a_ty_raw_CONS =
  bnfNCONS (λf. SUM_MAP I (MAP (b_ty_rawMAP f)))
    (bnfICONS (λf. a_ty_raw_fcarrier_ABS ∘ (λf. SUM_MAP I (MAP (b_ty_rawMAP f))) f)
       (S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG (BIMG (BIMG $= ∘ b_ty_rawSET) ∘ set) ∘ setR) ∘ a_ty_raw_fcarrier_REP))
    a_ty_raw_REP a_ty_raw_ABS -/
def a_ty_raw_CONS : Unit ⊕ List (b_ty_raw a_ty_raw) → a_ty_raw
  | .inl _ => ⟨.A1⟩
  | .inr xs => ⟨.B1 (xs.map fun x => match b_ty_raw_REP x with
    | .inl _ => .B2
    | .inr y => .A2 y.val)⟩

/- HOL4: ∃rep.
    TYPE_DEFINITION
      (bnfIALG
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setL)
                  (BIMG
                     (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setL)
                        (BIMG
                           (S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setL)
                              (BIMG
                                 (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
                                    (BIMG
                                       (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
                                          (BIMG
                                             (S
                                                ($UNION ∘
                                                 BIMG
                                                   (S ($UNION ∘ BIMG $= ∘ setFST)
                                                      (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘
                                                 setL)
                                                (BIMG
                                                   (S ($UNION ∘ BIMG (K ∅) ∘ setL)
                                                      (BIMG
                                                         (S
                                                            ($UNION ∘
                                                             BIMG
                                                               (S
                                                                  ($UNION ∘
                                                                   BIMG (BIMG (BIMG $= ∘ expdecAST_rawSET) ∘ set) ∘
                                                                   setFST) (BIMG $= ∘ setSND)) ∘ setL)
                                                            (BIMG
                                                               (S
                                                                  ($UNION ∘
                                                                   BIMG
                                                                     (S
                                                                        ($UNION ∘
                                                                         BIMG
                                                                           (BIMG
                                                                              (S
                                                                                 ($UNION ∘ BIMG $= ∘
                                                                                  expdostmtAST_rawSET1)
                                                                                 (BIMG (BIMG $= ∘ expdecAST_rawSET) ∘
                                                                                  expdostmtAST_rawSET2)) ∘ set) ∘ setFST)
                                                                        (BIMG $= ∘ setSND)) ∘ setL)
                                                                  (BIMG
                                                                     (S ($UNION ∘ BIMG $= ∘ setFST)
                                                                        (BIMG
                                                                           (BIMG
                                                                              (S ($UNION ∘ BIMG (K ∅) ∘ setFST)
                                                                                 (BIMG $= ∘ setSND)) ∘ set) ∘ setSND)) ∘
                                                                   setR)) ∘ setR)) ∘ setR)) ∘ setR)) ∘ setR)) ∘ setR)) ∘
                               setR)) ∘ setR)) ∘ setR)) ∘ setR))
         (λf.
            expAST_raw_fcarrier_ABS ∘
            (λf.
               SUM_MAP I
                 (SUM_MAP (I ## MAP f)
                    (SUM_MAP (I ## MAP f)
                       (SUM_MAP (MAP f)
                          (SUM_MAP (f ## f)
                             (SUM_MAP (I ## f)
                                (SUM_MAP (f ## f ## f)
                                   (SUM_MAP I
                                      (SUM_MAP (MAP (expdecAST_rawMAP f) ## f)
                                         (SUM_MAP (MAP (expdostmtAST_rawMAP f (expdecAST_rawMAP f)) ## f)
                                            (f ## MAP (I ## f)))))))))))) f)
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setL)
                  (BIMG
                     (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setL)
                        (BIMG
                           (S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setL)
                              (BIMG
                                 (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
                                    (BIMG
                                       (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
                                          (BIMG
                                             (S
                                                ($UNION ∘
                                                 BIMG
                                                   (S ($UNION ∘ BIMG $= ∘ setFST)
                                                      (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘
                                                 setL)
                                                (BIMG
                                                   (S ($UNION ∘ BIMG (K ∅) ∘ setL)
                                                      (BIMG
                                                         (S
                                                            ($UNION ∘
                                                             BIMG
                                                               (S
                                                                  ($UNION ∘
                                                                   BIMG (BIMG (BIMG $= ∘ expdecAST_rawSET) ∘ set) ∘
                                                                   setFST) (BIMG $= ∘ setSND)) ∘ setL)
                                                            (BIMG
                                                               (S
                                                                  ($UNION ∘
                                                                   BIMG
                                                                     (S
                                                                        ($UNION ∘
                                                                         BIMG
                                                                           (BIMG
                                                                              (S
                                                                                 ($UNION ∘ BIMG $= ∘
                                                                                  expdostmtAST_rawSET1)
                                                                                 (BIMG (BIMG $= ∘ expdecAST_rawSET) ∘
                                                                                  expdostmtAST_rawSET2)) ∘ set) ∘ setFST)
                                                                        (BIMG $= ∘ setSND)) ∘ setL)
                                                                  (BIMG
                                                                     (S ($UNION ∘ BIMG $= ∘ setFST)
                                                                        (BIMG
                                                                           (BIMG
                                                                              (S ($UNION ∘ BIMG (K ∅) ∘ setFST)
                                                                                 (BIMG $= ∘ setSND)) ∘ set) ∘ setSND)) ∘
                                                                   setR)) ∘ setR)) ∘ setR)) ∘ setR)) ∘ setR)) ∘ setR)) ∘
                               setR)) ∘ setR)) ∘ setR)) ∘ setR) ∘ expAST_raw_fcarrier_REP)) rep -/
structure expAST_raw where
  val : expAST

namespace Aux
def decVal (d : expdecAST_raw expAST_raw) : expdecAST :=
  match expdecAST_raw_REP d with
  | .inl (s,t) => .expdecTysig s t
  | .inr (.inl (p,x)) => .expdecPatbind p x.val
  | .inr (.inr (s,ps,x)) => .expdecFunbind s ps x.val

def stmtVal (s : expdostmtAST_raw expAST_raw (expdecAST_raw expAST_raw)) : expdostmtAST :=
  match expdostmtAST_raw_REP s with
  | .inl x => .expdostmtExp x.val
  | .inr (.inl (p,x)) => .expdostmtBind p x.val
  | .inr (.inr ds) => .expdostmtLet (ds.map decVal)

abbrev Layer (E D S : Type) :=
  (string) ⊕
  (string × List E) ⊕
  (Unit × List E) ⊕
  (List E) ⊕
  (E × E) ⊕
  (patAST × E) ⊕
  (E × E × E) ⊕
  (litAST) ⊕
  (List D × E) ⊕
  (List S × E) ⊕
  (E × List (patAST × E))

def layerMap {E D S E' D' S' : Type} (e : E → E') (d : D → D') (s : S → S') :
    Layer E D S → Layer E' D' S' :=
  Sum.map (id)
    (Sum.map (Prod.map id (List.map e))
    (Sum.map (Prod.map id (List.map e))
    (Sum.map (List.map e)
    (Sum.map (Prod.map e e)
    (Sum.map (Prod.map id e)
    (Sum.map (Prod.map e (Prod.map e e))
    (Sum.map (id)
    (Sum.map (Prod.map (List.map d) e)
    (Sum.map (Prod.map (List.map s) e)
    (Prod.map e (List.map (Prod.map id e))))))))))))
end Aux

/- HOL4: expAST_raw_CONS =
  bnfNCONS
    (λf.
       SUM_MAP I
         (SUM_MAP (I ## MAP f)
            (SUM_MAP (I ## MAP f)
               (SUM_MAP (MAP f)
                  (SUM_MAP (f ## f)
                     (SUM_MAP (I ## f)
                        (SUM_MAP (f ## f ## f)
                           (SUM_MAP I
                              (SUM_MAP (MAP (expdecAST_rawMAP f) ## f)
                                 (SUM_MAP (MAP (expdostmtAST_rawMAP f (expdecAST_rawMAP f)) ## f) (f ## MAP (I ## f))))))))))))
    (bnfICONS
       (λf.
          expAST_raw_fcarrier_ABS ∘
          (λf.
             SUM_MAP I
               (SUM_MAP (I ## MAP f)
                  (SUM_MAP (I ## MAP f)
                     (SUM_MAP (MAP f)
                        (SUM_MAP (f ## f)
                           (SUM_MAP (I ## f)
                              (SUM_MAP (f ## f ## f)
                                 (SUM_MAP I
                                    (SUM_MAP (MAP (expdecAST_rawMAP f) ## f)
                                       (SUM_MAP (MAP (expdostmtAST_rawMAP f (expdecAST_rawMAP f)) ## f)
                                          (f ## MAP (I ## f)))))))))))) f)
       (S ($UNION ∘ BIMG (K ∅) ∘ setL)
          (BIMG
             (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setL)
                (BIMG
                   (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (BIMG $= ∘ set) ∘ setSND)) ∘ setL)
                      (BIMG
                         (S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setL)
                            (BIMG
                               (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
                                  (BIMG
                                     (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
                                        (BIMG
                                           (S
                                              ($UNION ∘
                                               BIMG
                                                 (S ($UNION ∘ BIMG $= ∘ setFST)
                                                    (BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setSND)) ∘
                                               setL)
                                              (BIMG
                                                 (S ($UNION ∘ BIMG (K ∅) ∘ setL)
                                                    (BIMG
                                                       (S
                                                          ($UNION ∘
                                                           BIMG
                                                             (S
                                                                ($UNION ∘
                                                                 BIMG (BIMG (BIMG $= ∘ expdecAST_rawSET) ∘ set) ∘ setFST)
                                                                (BIMG $= ∘ setSND)) ∘ setL)
                                                          (BIMG
                                                             (S
                                                                ($UNION ∘
                                                                 BIMG
                                                                   (S
                                                                      ($UNION ∘
                                                                       BIMG
                                                                         (BIMG
                                                                            (S ($UNION ∘ BIMG $= ∘ expdostmtAST_rawSET1)
                                                                               (BIMG (BIMG $= ∘ expdecAST_rawSET) ∘
                                                                                expdostmtAST_rawSET2)) ∘ set) ∘ setFST)
                                                                      (BIMG $= ∘ setSND)) ∘ setL)
                                                                (BIMG
                                                                   (S ($UNION ∘ BIMG $= ∘ setFST)
                                                                      (BIMG
                                                                         (BIMG
                                                                            (S ($UNION ∘ BIMG (K ∅) ∘ setFST)
                                                                               (BIMG $= ∘ setSND)) ∘ set) ∘ setSND)) ∘
                                                                 setR)) ∘ setR)) ∘ setR)) ∘ setR)) ∘ setR)) ∘ setR)) ∘
                             setR)) ∘ setR)) ∘ setR)) ∘ setR) ∘ expAST_raw_fcarrier_REP)) expAST_raw_REP expAST_raw_ABS -/
def expAST_raw_CONS : Aux.Layer expAST_raw (expdecAST_raw expAST_raw)
    (expdostmtAST_raw expAST_raw (expdecAST_raw expAST_raw)) → expAST_raw
  | .inl x => ⟨.expVar x⟩
  | .inr (.inl p) => ⟨.expCon p.1 (p.2.map expAST_raw.val)⟩
  | .inr (.inr (.inl p)) => ⟨.expOp p.1 (p.2.map expAST_raw.val)⟩
  | .inr (.inr (.inr (.inl x))) => ⟨.expTup (x.map expAST_raw.val)⟩
  | .inr (.inr (.inr (.inr (.inl p)))) => ⟨.expApp p.1.val p.2.val⟩
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) => ⟨.expAbs p.1 p.2.val⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => ⟨.expIf p.1.val p.2.1.val p.2.2.val⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => ⟨.expLit x⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))) => ⟨.expLet (p.1.map Aux.decVal) p.2.val⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))))) => ⟨.expDo (p.1.map Aux.stmtVal) p.2.val⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (p)))))))))) => ⟨.expCase p.1.val (p.2.map (Prod.map id expAST_raw.val))⟩

/- HOL4: (∀a. a_ty_ABS (a_ty_REP a) = a) ∧ ∀r. (λx. T) r ⇔ a_ty_REP (a_ty_ABS r) = r -/
def Aux.a_tyIso : Aux.Iso a_ty (a_ty_raw) := Aux.iso (⟨a_ty_raw.val, a_ty_raw.mk, fun _ => rfl, fun _ => rfl⟩)

/- HOL4: (∀a. a_ty_ABS (a_ty_REP a) = a) ∧ ∀r. (λx. T) r ⇔ a_ty_REP (a_ty_ABS r) = r -/
def a_ty_ABS := Aux.a_tyIso.abs
/- HOL4: (∀a. a_ty_ABS (a_ty_REP a) = a) ∧ ∀r. (λx. T) r ⇔ a_ty_REP (a_ty_ABS r) = r -/
def a_ty_REP := Aux.a_tyIso.rep

/- HOL4: (∀a. b_ty_ABS (b_ty_REP a) = a) ∧ ∀r. (λx. T) r ⇔ b_ty_REP (b_ty_ABS r) = r -/
def Aux.b_tyIso : Aux.Iso b_ty (b_ty_raw a_ty_raw) := Aux.iso (by
  let f : Unit ⊕ a_ty_raw → b_ty
    | .inl _ => .B2
    | .inr a => .A2 a.val
  let g : b_ty → Unit ⊕ a_ty_raw
    | .B2 => .inl ()
    | .A2 a => .inr ⟨a⟩
  exact ⟨f ∘ b_ty_raw.val, b_ty_raw.mk ∘ g, by intro x; cases x <;> rfl,
    by rintro ⟨u | a⟩ <;> rfl⟩)

/- HOL4: (∀a. b_ty_ABS (b_ty_REP a) = a) ∧ ∀r. (λx. T) r ⇔ b_ty_REP (b_ty_ABS r) = r -/
def b_ty_ABS := Aux.b_tyIso.abs
/- HOL4: (∀a. b_ty_ABS (b_ty_REP a) = a) ∧ ∀r. (λx. T) r ⇔ b_ty_REP (b_ty_ABS r) = r -/
def b_ty_REP := Aux.b_tyIso.rep

/- HOL4: (∀a. expAST_ABS (expAST_REP a) = a) ∧ ∀r. (λx. T) r ⇔ expAST_REP (expAST_ABS r) = r -/
def Aux.expASTIso : Aux.Iso expAST (expAST_raw) := Aux.iso (⟨expAST_raw.val, expAST_raw.mk, fun _ => rfl, fun _ => rfl⟩)

/- HOL4: (∀a. expAST_ABS (expAST_REP a) = a) ∧ ∀r. (λx. T) r ⇔ expAST_REP (expAST_ABS r) = r -/
def expAST_ABS := Aux.expASTIso.abs
/- HOL4: (∀a. expAST_ABS (expAST_REP a) = a) ∧ ∀r. (λx. T) r ⇔ expAST_REP (expAST_ABS r) = r -/
def expAST_REP := Aux.expASTIso.rep

/- HOL4: (∀a. expdecAST_ABS (expdecAST_REP a) = a) ∧ ∀r. (λx. T) r ⇔ expdecAST_REP (expdecAST_ABS r) = r -/
def Aux.expdecASTIso : Aux.Iso expdecAST (expdecAST_raw expAST_raw) := Aux.iso (by
  refine ⟨(fun x => match x.val with
    | .inl (s,t) => .expdecTysig s t
    | .inr (.inl (p,e)) => .expdecPatbind p e.val
    | .inr (.inr (s,ps,e)) => .expdecFunbind s ps e.val), (fun x => match x with
    | .expdecTysig s t => ⟨.inl (s,t)⟩
    | .expdecPatbind p e => ⟨.inr (.inl (p,⟨e⟩))⟩
    | .expdecFunbind s ps e => ⟨.inr (.inr (s,ps,⟨e⟩))⟩), ?_, ?_⟩
  · intro x; cases x <;> rfl
  · rintro ⟨x | y | z⟩ <;> rfl)

/- HOL4: (∀a. expdecAST_ABS (expdecAST_REP a) = a) ∧ ∀r. (λx. T) r ⇔ expdecAST_REP (expdecAST_ABS r) = r -/
def expdecAST_ABS := Aux.expdecASTIso.abs
/- HOL4: (∀a. expdecAST_ABS (expdecAST_REP a) = a) ∧ ∀r. (λx. T) r ⇔ expdecAST_REP (expdecAST_ABS r) = r -/
def expdecAST_REP := Aux.expdecASTIso.rep

/- HOL4: (∀a. expdostmtAST_ABS (expdostmtAST_REP a) = a) ∧ ∀r. (λx. T) r ⇔ expdostmtAST_REP (expdostmtAST_ABS r) = r -/
def Aux.expdostmtASTIso : Aux.Iso expdostmtAST (expdostmtAST_raw expAST_raw (expdecAST_raw expAST_raw)) := Aux.iso (by
  refine ⟨(fun x => match x.val with
    | .inl e => .expdostmtExp e.val
    | .inr (.inl (p,e)) => .expdostmtBind p e.val
    | .inr (.inr ds) => .expdostmtLet (ds.map expdecAST_ABS)), (fun x => match x with
    | .expdostmtExp e => ⟨.inl ⟨e⟩⟩
    | .expdostmtBind p e => ⟨.inr (.inl (p,⟨e⟩))⟩
    | .expdostmtLet ds => ⟨.inr (.inr (ds.map expdecAST_REP))⟩), ?_, ?_⟩
  · intro x; cases x <;> simp [expdecAST_ABS, expdecAST_REP, Function.comp_def, Aux.expdecASTIso.left]
  · rintro ⟨x | y | z⟩ <;> simp [expdecAST_ABS, expdecAST_REP, Function.comp_def, Aux.expdecASTIso.right])

/- HOL4: (∀a. expdostmtAST_ABS (expdostmtAST_REP a) = a) ∧ ∀r. (λx. T) r ⇔ expdostmtAST_REP (expdostmtAST_ABS r) = r -/
def expdostmtAST_ABS := Aux.expdostmtASTIso.abs
/- HOL4: (∀a. expdostmtAST_ABS (expdostmtAST_REP a) = a) ∧ ∀r. (λx. T) r ⇔ expdostmtAST_REP (expdostmtAST_ABS r) = r -/
def expdostmtAST_REP := Aux.expdostmtASTIso.rep

/- HOL4: a_ty_CONS = a_ty_ABS ∘ a_ty_raw_CONS ∘ SUM_MAP I (MAP b_ty_REP) -/
def a_ty_CONS := a_ty_ABS ∘ a_ty_raw_CONS ∘
  Sum.map id (List.map b_ty_REP)

/- HOL4: b_ty_CONS = b_ty_ABS ∘ b_ty_raw_CONS ∘ SUM_MAP I a_ty_REP -/
def b_ty_CONS := b_ty_ABS ∘ b_ty_raw_CONS ∘
  Sum.map id a_ty_REP

/- HOL4: expAST_CONS =
  expAST_ABS ∘ expAST_raw_CONS ∘
  SUM_MAP I
    (SUM_MAP (I ## MAP expAST_REP)
       (SUM_MAP (I ## MAP expAST_REP)
          (SUM_MAP (MAP expAST_REP)
             (SUM_MAP (expAST_REP ## expAST_REP)
                (SUM_MAP (I ## expAST_REP)
                   (SUM_MAP (expAST_REP ## expAST_REP ## expAST_REP)
                      (SUM_MAP I
                         (SUM_MAP (MAP expdecAST_REP ## expAST_REP)
                            (SUM_MAP (MAP expdostmtAST_REP ## expAST_REP) (expAST_REP ## MAP (I ## expAST_REP))))))))))) -/
def expAST_CONS := expAST_ABS ∘ expAST_raw_CONS ∘
  Aux.layerMap expAST_REP expdecAST_REP expdostmtAST_REP

/- HOL4: expdecAST_CONS = expdecAST_ABS ∘ expdecAST_raw_CONS ∘ SUM_MAP I (SUM_MAP (I ## expAST_REP) (I ## I ## expAST_REP)) -/
def expdecAST_CONS := expdecAST_ABS ∘ expdecAST_raw_CONS ∘
  Sum.map id (Sum.map (Prod.map id expAST_REP) (Prod.map id (Prod.map id expAST_REP)))

/- HOL4: expdostmtAST_CONS =
  expdostmtAST_ABS ∘ expdostmtAST_raw_CONS ∘ SUM_MAP expAST_REP (SUM_MAP (I ## expAST_REP) (MAP expdecAST_REP)) -/
def expdostmtAST_CONS := expdostmtAST_ABS ∘ expdostmtAST_raw_CONS ∘
  Sum.map expAST_REP (Sum.map (Prod.map id expAST_REP) (List.map expdecAST_REP))

end ml_translator_test
