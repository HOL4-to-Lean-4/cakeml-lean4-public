import CakeML.Prelude.InitialAlgebra
import CakeML.Translator.MlTranslatorTestRaw

noncomputable section
open Classical
namespace ml_translator_test
open HOL
variable {α : Type}

namespace Aux
abbrev AuxLayer (A X : Type) := Unit ⊕ (X × X) ⊕ A
abbrev TreeLayer (A X : Type) := A ⊕ (X × X) ⊕ Option (induction_aux_raw X)
abbrev ALayer (X : Type) := Unit ⊕ List (b_ty_raw X)
abbrev ExpLayer (X : Type) := Layer X (expdecAST_raw X) (expdostmtAST_raw X (expdecAST_raw X))

def inverseOnRange {X Y : Type} (w : X) (rep : X → Y) (y : Y) : X :=
  if h : ∃ x, rep x = y then Classical.choose h
  else Classical.choice (show Nonempty (Y → X) from ⟨fun _ => w⟩) y
end Aux

/- HOL4: ∃rep. TYPE_DEFINITION (λy. T) rep -/
structure induction_aux_raw_carrier (α : Type) where
  val : set (ordinal (Aux.AuxLayer α (ordinal Nat)))

/- HOL4: ∃rep. TYPE_DEFINITION (λy. T) rep -/
def induction_aux_raw_carrier_ABS : set (ordinal (Aux.AuxLayer α (ordinal Nat))) → induction_aux_raw_carrier α :=
  Classical.choice ⟨induction_aux_raw_carrier.mk⟩

/- HOL4: ∃rep. TYPE_DEFINITION (λy. T) rep -/
def induction_aux_raw_carrier_REP : induction_aux_raw_carrier α → set (ordinal (Aux.AuxLayer α (ordinal Nat))) :=
  Classical.choice ⟨induction_aux_raw_carrier.val⟩

/- HOL4: ∃rep. TYPE_DEFINITION (λx. T) rep -/
structure induction_aux_raw_fcarrier (α : Type) where
  val : Aux.AuxLayer α (induction_aux_raw_carrier α)

/- HOL4: (∀a. induction_aux_raw_fcarrier_ABS (induction_aux_raw_fcarrier_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ induction_aux_raw_fcarrier_REP (induction_aux_raw_fcarrier_ABS r) = r -/
def Aux.induction_aux_rawF : Aux.Iso (induction_aux_raw_fcarrier α) (Aux.AuxLayer α (induction_aux_raw_carrier α)) :=
  Aux.iso ⟨induction_aux_raw_fcarrier.mk, induction_aux_raw_fcarrier.val, fun _ => rfl, fun _ => rfl⟩

/- HOL4: (∀a. induction_aux_raw_fcarrier_ABS (induction_aux_raw_fcarrier_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ induction_aux_raw_fcarrier_REP (induction_aux_raw_fcarrier_ABS r) = r -/
def induction_aux_raw_fcarrier_ABS := (@Aux.induction_aux_rawF α).abs
/- HOL4: (∀a. induction_aux_raw_fcarrier_ABS (induction_aux_raw_fcarrier_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ induction_aux_raw_fcarrier_REP (induction_aux_raw_fcarrier_ABS r) = r -/
def induction_aux_raw_fcarrier_REP := (@Aux.induction_aux_rawF α).rep

/- HOL4: ∃rep. TYPE_DEFINITION (λy. T) rep -/
structure induction_tree_raw_carrier (α : Type) where
  val : set (ordinal (Aux.TreeLayer α (ordinal Nat)))

/- HOL4: ∃rep. TYPE_DEFINITION (λy. T) rep -/
def induction_tree_raw_carrier_ABS : set (ordinal (Aux.TreeLayer α (ordinal Nat))) → induction_tree_raw_carrier α :=
  Classical.choice ⟨induction_tree_raw_carrier.mk⟩

/- HOL4: ∃rep. TYPE_DEFINITION (λy. T) rep -/
def induction_tree_raw_carrier_REP : induction_tree_raw_carrier α → set (ordinal (Aux.TreeLayer α (ordinal Nat))) :=
  Classical.choice ⟨induction_tree_raw_carrier.val⟩

/- HOL4: ∃rep. TYPE_DEFINITION (λx. T) rep -/
structure induction_tree_raw_fcarrier (α : Type) where
  val : Aux.TreeLayer α (induction_tree_raw_carrier α)

/- HOL4: (∀a. induction_tree_raw_fcarrier_ABS (induction_tree_raw_fcarrier_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ induction_tree_raw_fcarrier_REP (induction_tree_raw_fcarrier_ABS r) = r -/
def Aux.induction_tree_rawF : Aux.Iso (induction_tree_raw_fcarrier α) (Aux.TreeLayer α (induction_tree_raw_carrier α)) :=
  Aux.iso ⟨induction_tree_raw_fcarrier.mk, induction_tree_raw_fcarrier.val, fun _ => rfl, fun _ => rfl⟩

/- HOL4: (∀a. induction_tree_raw_fcarrier_ABS (induction_tree_raw_fcarrier_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ induction_tree_raw_fcarrier_REP (induction_tree_raw_fcarrier_ABS r) = r -/
def induction_tree_raw_fcarrier_ABS := (@Aux.induction_tree_rawF α).abs
/- HOL4: (∀a. induction_tree_raw_fcarrier_ABS (induction_tree_raw_fcarrier_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ induction_tree_raw_fcarrier_REP (induction_tree_raw_fcarrier_ABS r) = r -/
def induction_tree_raw_fcarrier_REP := (@Aux.induction_tree_rawF α).rep

/- HOL4: ∃rep. TYPE_DEFINITION (λy. T) rep -/
structure a_ty_raw_carrier where
  val : set (ordinal (Aux.ALayer (ordinal Nat)))

/- HOL4: ∃rep. TYPE_DEFINITION (λy. T) rep -/
def a_ty_raw_carrier_ABS : set (ordinal (Aux.ALayer (ordinal Nat))) → a_ty_raw_carrier :=
  Classical.choice ⟨a_ty_raw_carrier.mk⟩

/- HOL4: ∃rep. TYPE_DEFINITION (λy. T) rep -/
def a_ty_raw_carrier_REP : a_ty_raw_carrier → set (ordinal (Aux.ALayer (ordinal Nat))) :=
  Classical.choice ⟨a_ty_raw_carrier.val⟩

/- HOL4: ∃rep. TYPE_DEFINITION (λx. T) rep -/
structure a_ty_raw_fcarrier where
  val : Aux.ALayer (a_ty_raw_carrier)

/- HOL4: (∀a. a_ty_raw_fcarrier_ABS (a_ty_raw_fcarrier_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ a_ty_raw_fcarrier_REP (a_ty_raw_fcarrier_ABS r) = r -/
def Aux.a_ty_rawF : Aux.Iso (a_ty_raw_fcarrier) (Aux.ALayer (a_ty_raw_carrier)) :=
  Aux.iso ⟨a_ty_raw_fcarrier.mk, a_ty_raw_fcarrier.val, fun _ => rfl, fun _ => rfl⟩

/- HOL4: (∀a. a_ty_raw_fcarrier_ABS (a_ty_raw_fcarrier_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ a_ty_raw_fcarrier_REP (a_ty_raw_fcarrier_ABS r) = r -/
def a_ty_raw_fcarrier_ABS := (@Aux.a_ty_rawF).abs
/- HOL4: (∀a. a_ty_raw_fcarrier_ABS (a_ty_raw_fcarrier_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ a_ty_raw_fcarrier_REP (a_ty_raw_fcarrier_ABS r) = r -/
def a_ty_raw_fcarrier_REP := (@Aux.a_ty_rawF).rep

/- HOL4: ∃rep. TYPE_DEFINITION (λy. T) rep -/
structure expAST_raw_carrier where
  val : set (ordinal (Aux.ExpLayer (ordinal Nat)))

/- HOL4: ∃rep. TYPE_DEFINITION (λy. T) rep -/
def expAST_raw_carrier_ABS : set (ordinal (Aux.ExpLayer (ordinal Nat))) → expAST_raw_carrier :=
  Classical.choice ⟨expAST_raw_carrier.mk⟩

/- HOL4: ∃rep. TYPE_DEFINITION (λy. T) rep -/
def expAST_raw_carrier_REP : expAST_raw_carrier → set (ordinal (Aux.ExpLayer (ordinal Nat))) :=
  Classical.choice ⟨expAST_raw_carrier.val⟩

/- HOL4: ∃rep. TYPE_DEFINITION (λx. T) rep -/
structure expAST_raw_fcarrier where
  val : Aux.ExpLayer (expAST_raw_carrier)

/- HOL4: (∀a. expAST_raw_fcarrier_ABS (expAST_raw_fcarrier_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ expAST_raw_fcarrier_REP (expAST_raw_fcarrier_ABS r) = r -/
def Aux.expAST_rawF : Aux.Iso (expAST_raw_fcarrier) (Aux.ExpLayer (expAST_raw_carrier)) :=
  Aux.iso ⟨expAST_raw_fcarrier.mk, expAST_raw_fcarrier.val, fun _ => rfl, fun _ => rfl⟩

/- HOL4: (∀a. expAST_raw_fcarrier_ABS (expAST_raw_fcarrier_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ expAST_raw_fcarrier_REP (expAST_raw_fcarrier_ABS r) = r -/
def expAST_raw_fcarrier_ABS := (@Aux.expAST_rawF).abs
/- HOL4: (∀a. expAST_raw_fcarrier_ABS (expAST_raw_fcarrier_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ expAST_raw_fcarrier_REP (expAST_raw_fcarrier_ABS r) = r -/
def expAST_raw_fcarrier_REP := (@Aux.expAST_rawF).rep

namespace Aux
def foldAux {X : Type} (f : AuxLayer α X → X) : induction_aux_raw α → X
  | .tip => f (.inl ())
  | .branch l r => f (.inr (.inl (foldAux f l, foldAux f r)))
  | .leaf x => f (.inr (.inr x))

mutual
def foldTree {X : Type} (f : TreeLayer α X → X) : induction_tree α → X
  | .IndTip a => f (.inl a)
  | .IndBranch l r => f (.inr (.inl (foldTree f l, foldTree f r)))
  | .IndLink none => f (.inr (.inr none))
  | .IndLink (some a) => f (.inr (.inr (some (foldLink f a))))

def foldLink {X : Type} (f : TreeLayer α X → X) : induction_aux α → induction_aux_raw X
  | .IndAuxTip => .tip
  | .IndAuxBranch l r => .branch (foldLink f l) (foldLink f r)
  | .IndAux x => .leaf (foldTree f x)
end

mutual
def foldA {X : Type} (f : ALayer X → X) : a_ty → X
  | .A1 => f (.inl ())
  | .B1 bs => f (.inr (bs.map fun b => foldB f b))

def foldB {X : Type} (f : ALayer X → X) : b_ty → b_ty_raw X
  | .B2 => b_ty_raw_ABS (.inl ())
  | .A2 a => b_ty_raw_ABS (.inr (foldA f a))
end

mutual
def foldE {X : Type} (f : ExpLayer X → X) : expAST → X
  | .expVar a => f (.inl a)
  | .expCon s es => f (.inr (.inl (s,es.map fun x => foldE f x)))
  | .expOp u es => f (.inr (.inr (.inl (u,es.map fun x => foldE f x))))
  | .expTup es => f (.inr (.inr (.inr (.inl (es.map fun x => foldE f x)))))
  | .expApp l r => f (.inr (.inr (.inr (.inr (.inl (foldE f l, foldE f r))))))
  | .expAbs p e => f (.inr (.inr (.inr (.inr (.inr (.inl (p, foldE f e)))))))
  | .expIf b t e => f (.inr (.inr (.inr (.inr (.inr (.inr (.inl (foldE f b, foldE f t, foldE f e))))))))
  | .expLit l => f (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))))
  | .expLet ds e => f (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ds.map (fun d => foldD f d), foldE f e))))))))))
  | .expDo ss e => f (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ss.map (fun t => foldS f t), foldE f e)))))))))))
  | .expCase e ps => f (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((foldE f e, ps.map fun p => (p.1,foldE f p.2)))))))))))))
termination_by x => sizeOf x
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem (by assumption); simp_all; omega) |
    (rename_i h; have := List.sizeOf_lt_of_mem h; cases p; simp_all; omega)

def foldD {X : Type} (f : ExpLayer X → X) : expdecAST → expdecAST_raw X
  | .expdecTysig s t => expdecAST_raw_ABS (.inl (s,t))
  | .expdecPatbind p e => expdecAST_raw_ABS (.inr (.inl (p,foldE f e)))
  | .expdecFunbind s ps e => expdecAST_raw_ABS (.inr (.inr (s,ps,foldE f e)))
termination_by x => sizeOf x
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem (by assumption); simp_all; omega)

def foldS {X : Type} (f : ExpLayer X → X) : expdostmtAST → expdostmtAST_raw X (expdecAST_raw X)
  | .expdostmtExp e => expdostmtAST_raw_ABS (.inl (foldE f e))
  | .expdostmtBind p e => expdostmtAST_raw_ABS (.inr (.inl (p,foldE f e)))
  | .expdostmtLet ds => expdostmtAST_raw_ABS (.inr (.inr (ds.map fun d => foldD f d)))
termination_by x => sizeOf x
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem (by assumption); simp_all; omega)
end
end Aux

/- HOL4: (∀a. induction_aux_raw_ABS (induction_aux_raw_REP a) = a) ∧
  ∀r. bnfIALG
        (S ($UNION ∘ BIMG (K ∅) ∘ setL)
           (BIMG (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL) (BIMG (K ∅) ∘ setR)) ∘
            setR)) (λf. induction_aux_raw_fcarrier_ABS ∘ (λf. SUM_MAP I (SUM_MAP (f ## f) I)) f)
        (S ($UNION ∘ BIMG (K ∅) ∘ setL)
           (BIMG (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL) (BIMG (K ∅) ∘ setR)) ∘
            setR) ∘ induction_aux_raw_fcarrier_REP) r ⇔ induction_aux_raw_REP (induction_aux_raw_ABS r) = r -/
def induction_aux_raw_REP (x : induction_aux_raw α) :
    HOL.Aux.AlgProduct (induction_aux_raw_carrier α) (induction_aux_raw_fcarrier α) :=
  fun i => Aux.foldAux (i.2 ∘ induction_aux_raw_fcarrier_ABS) x

/- HOL4: (∀a. induction_aux_raw_ABS (induction_aux_raw_REP a) = a) ∧
  ∀r. bnfIALG
        (S ($UNION ∘ BIMG (K ∅) ∘ setL)
           (BIMG (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL) (BIMG (K ∅) ∘ setR)) ∘
            setR)) (λf. induction_aux_raw_fcarrier_ABS ∘ (λf. SUM_MAP I (SUM_MAP (f ## f) I)) f)
        (S ($UNION ∘ BIMG (K ∅) ∘ setL)
           (BIMG (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL) (BIMG (K ∅) ∘ setR)) ∘
            setR) ∘ induction_aux_raw_fcarrier_REP) r ⇔ induction_aux_raw_REP (induction_aux_raw_ABS r) = r -/
def induction_aux_raw_ABS := Aux.inverseOnRange (.tip : induction_aux_raw α) induction_aux_raw_REP

/- HOL4: (∀a. induction_tree_raw_ABS (induction_tree_raw_REP a) = a) ∧
  ∀r. bnfIALG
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
         induction_tree_raw_fcarrier_REP) r ⇔ induction_tree_raw_REP (induction_tree_raw_ABS r) = r -/
def induction_tree_raw_REP (x : induction_tree_raw α) :
    HOL.Aux.AlgProduct (induction_tree_raw_carrier α) (induction_tree_raw_fcarrier α) :=
  fun i => Aux.foldTree (i.2 ∘ induction_tree_raw_fcarrier_ABS) x.val

/- HOL4: (∀a. induction_tree_raw_ABS (induction_tree_raw_REP a) = a) ∧
  ∀r. bnfIALG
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
         induction_tree_raw_fcarrier_REP) r ⇔ induction_tree_raw_REP (induction_tree_raw_ABS r) = r -/
def induction_tree_raw_ABS := Aux.inverseOnRange (⟨.IndLink none⟩ : induction_tree_raw α) induction_tree_raw_REP

/- HOL4: (∀a. a_ty_raw_ABS (a_ty_raw_REP a) = a) ∧
  ∀r. bnfIALG (S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG (BIMG (BIMG $= ∘ b_ty_rawSET) ∘ set) ∘ setR))
        (λf. a_ty_raw_fcarrier_ABS ∘ (λf. SUM_MAP I (MAP (b_ty_rawMAP f))) f)
        (S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG (BIMG (BIMG $= ∘ b_ty_rawSET) ∘ set) ∘ setR) ∘ a_ty_raw_fcarrier_REP) r ⇔
      a_ty_raw_REP (a_ty_raw_ABS r) = r -/
def a_ty_raw_REP (x : a_ty_raw) :
    HOL.Aux.AlgProduct (a_ty_raw_carrier) (a_ty_raw_fcarrier) :=
  fun i => Aux.foldA (i.2 ∘ a_ty_raw_fcarrier_ABS) x.val

/- HOL4: (∀a. a_ty_raw_ABS (a_ty_raw_REP a) = a) ∧
  ∀r. bnfIALG (S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG (BIMG (BIMG $= ∘ b_ty_rawSET) ∘ set) ∘ setR))
        (λf. a_ty_raw_fcarrier_ABS ∘ (λf. SUM_MAP I (MAP (b_ty_rawMAP f))) f)
        (S ($UNION ∘ BIMG (K ∅) ∘ setL) (BIMG (BIMG (BIMG $= ∘ b_ty_rawSET) ∘ set) ∘ setR) ∘ a_ty_raw_fcarrier_REP) r ⇔
      a_ty_raw_REP (a_ty_raw_ABS r) = r -/
def a_ty_raw_ABS := Aux.inverseOnRange (⟨.A1⟩ : a_ty_raw) a_ty_raw_REP

/- HOL4: (∀a. expAST_raw_ABS (expAST_raw_REP a) = a) ∧
  ∀r. bnfIALG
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
                                                                                ($UNION ∘ BIMG $= ∘ expdostmtAST_rawSET1)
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
                                                                                ($UNION ∘ BIMG $= ∘ expdostmtAST_rawSET1)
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
                              setR)) ∘ setR)) ∘ setR)) ∘ setR) ∘ expAST_raw_fcarrier_REP) r ⇔
      expAST_raw_REP (expAST_raw_ABS r) = r -/
def expAST_raw_REP (x : expAST_raw) :
    HOL.Aux.AlgProduct (expAST_raw_carrier) (expAST_raw_fcarrier) :=
  fun i => Aux.foldE (i.2 ∘ expAST_raw_fcarrier_ABS) x.val

/- HOL4: (∀a. expAST_raw_ABS (expAST_raw_REP a) = a) ∧
  ∀r. bnfIALG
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
                                                                                ($UNION ∘ BIMG $= ∘ expdostmtAST_rawSET1)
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
                                                                                ($UNION ∘ BIMG $= ∘ expdostmtAST_rawSET1)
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
                              setR)) ∘ setR)) ∘ setR)) ∘ setR) ∘ expAST_raw_fcarrier_REP) r ⇔
      expAST_raw_REP (expAST_raw_ABS r) = r -/
def expAST_raw_ABS := Aux.inverseOnRange (⟨.expTup []⟩ : expAST_raw) expAST_raw_REP

end ml_translator_test
