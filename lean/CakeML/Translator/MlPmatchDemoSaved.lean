import CakeML.Translator.MlPmatchDemo
import CakeML.Aux.MCUPartB.PmatchCerts
import CakeML.Aux.MCUPartB.PmatchTree

open Classical
noncomputable section

namespace ml_pmatch_demo

open HOL semanticPrimitives
open ml_translator hiding Eq And

/- HOL4: ⊢ (LIST_TYPE (PAIR_TYPE ML_PMATCH_DEMO_TERM_TYPE ML_PMATCH_DEMO_TERM_TYPE) --> ML_PMATCH_DEMO_TERM_TYPE -->
 ML_PMATCH_DEMO_TERM_TYPE) vsubst_aux vsubst_aux_v -/
theorem vsubst_aux_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE ML_PMATCH_DEMO_TERM_TYPE ML_PMATCH_DEMO_TERM_TYPE)) (Arrow ML_PMATCH_DEMO_TERM_TYPE ML_PMATCH_DEMO_TERM_TYPE)
      vsubst_aux vsubst_aux_v := by exact _root_.Aux.MCUPartB.c_vsubst

/- HOL4: ⊢ (ML_PMATCH_DEMO_TERM_TYPE --> ML_PMATCH_DEMO_TERM_TYPE --> BOOL) vfree_in vfree_in_v -/
theorem vfree_in_v_thm :
    Arrow ML_PMATCH_DEMO_TERM_TYPE (Arrow ML_PMATCH_DEMO_TERM_TYPE BOOL) vfree_in vfree_in_v := by
  exact _root_.Aux.MCUPartB.toArr2 _root_.Aux.MCUPartB.vfree_in_ap

/- HOL4: ⊢ (b --> a --> a) variant variant_v -/
theorem variant_v_thm
    {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow b (Arrow a a) variant variant_v := by exact _root_.Aux.MCUPartB.c_variant a b

/- HOL4: ⊢ (ML_PMATCH_DEMO_TERM_TYPE --> ML_PMATCH_DEMO_TERM_TYPE --> LIST_TYPE CHAR) TRANS trans_v -/
theorem trans_v_thm :
    Arrow ML_PMATCH_DEMO_TERM_TYPE (Arrow ML_PMATCH_DEMO_TERM_TYPE (LIST_TYPE CHAR))
      TRANS trans_v := by exact _root_.Aux.MCUPartB.c_trans

/- HOL4: [EqualityType b]
⊢ (b --> LIST_TYPE (PAIR_TYPE a b) --> a --> a) rev_assocd rev_assocd_v -/
theorem rev_assocd_v_thm
    {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    EqualityType b →
    Arrow b (Arrow (LIST_TYPE (PAIR_TYPE a b)) (Arrow a a)) rev_assocd rev_assocd_v := by
  exact fun hb => _root_.Aux.MCUPartB.toArr3 fun x l d => _root_.Aux.MCUPartB.rev_assocd_ap a b hb x d l

/- HOL4: ⊢ (ML_PMATCH_DEMO_TERM_TYPE --> BOOL) is_var is_var_v -/
theorem is_var_v_thm :
    Arrow ML_PMATCH_DEMO_TERM_TYPE BOOL is_var is_var_v := by exact _root_.Aux.MCUPartB.c_is_var

/- HOL4: [PRECONDITION (foo_side v106 v108 v107)]
⊢ (Eq (a --> LIST_TYPE (LIST_TYPE NUM)) v106 --> Eq a v108 --> Eq NUM v107 --> NUM) foo foo_v -/
theorem foo_v_thm
    {α : Type} [Nonempty α] (a : α → v → Prop)
    (v106 : α → List (List Nat)) (v108 : α) (v107 : Nat) :
    PRECONDITION (foo_side v106 v108 v107) →
    Arrow (ml_translator.Eq (Arrow a (LIST_TYPE (LIST_TYPE NUM))) v106) (Arrow (ml_translator.Eq a v108) (Arrow (ml_translator.Eq NUM v107) NUM))
      foo foo_v := by
  exact fun _ => _root_.Aux.M7PartE.eqArr3 (_root_.Aux.MCUPartB.c_foo a v106 v108 v107)

/- HOL4: ⊢ (LIST_TYPE (PAIR_TYPE ML_PMATCH_DEMO_TERM_TYPE ML_PMATCH_DEMO_TERM_TYPE) --> ML_PMATCH_DEMO_TERM_TYPE -->
 ML_PMATCH_DEMO_TERM_TYPE) foo1 foo1_v -/
theorem foo1_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE ML_PMATCH_DEMO_TERM_TYPE ML_PMATCH_DEMO_TERM_TYPE)) (Arrow ML_PMATCH_DEMO_TERM_TYPE ML_PMATCH_DEMO_TERM_TYPE)
      foo1 foo1_v := by exact _root_.Aux.MCUPartB.c_foo1

/- HOL4: ⊢ ((a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a) FILTER filter_v -/
theorem filter_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (LIST_TYPE a)) FILTER filter_v := by
  exact _root_.Aux.MCUPartB.toArr2 (_root_.Aux.MCUPartB.filter_ap a)

/- HOL4: ⊢ ((a --> BOOL) --> LIST_TYPE a --> BOOL) EXISTS exists_v -/
theorem exists_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) BOOL) EXISTS exists_v := by
  exact _root_.Aux.MCUPartB.toArr2 (_root_.Aux.MCUPartB.exists_ap a)

/- HOL4: ⊢ (ML_PMATCH_DEMO_EXP_TYPE --> OPTION_TYPE (PAIR_TYPE ML_PMATCH_DEMO_EXP_TYPE ML_PMATCH_DEMO_EXP_TYPE)) dest_Seq
  dest_seq_v -/
theorem dest_seq_v_thm :
    Arrow ML_PMATCH_DEMO_EXP_TYPE (OPTION_TYPE (PAIR_TYPE ML_PMATCH_DEMO_EXP_TYPE ML_PMATCH_DEMO_EXP_TYPE))
      dest_Seq dest_seq_v := by exact _root_.Aux.MCUPartB.c_dest_seq

/- HOL4: ⊢ (ML_PMATCH_DEMO_TYPE_TYPE --> ML_PMATCH_DEMO_TYPE_TYPE) codomain codomain_v -/
theorem codomain_v_thm :
    Arrow ML_PMATCH_DEMO_TYPE_TYPE ML_PMATCH_DEMO_TYPE_TYPE codomain codomain_v := by
  exact _root_.Aux.MCUPartB.c_codomain

/- HOL4: ⊢ (ML_PMATCH_DEMO_TREE_TYPE a --> a --> ML_PMATCH_DEMO_TREE_TYPE a --> ML_PMATCH_DEMO_TREE_TYPE a) balance_black
  balance_black_v -/
theorem balance_black_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (ML_PMATCH_DEMO_TREE_TYPE a) (Arrow a (Arrow (ML_PMATCH_DEMO_TREE_TYPE a) (ML_PMATCH_DEMO_TREE_TYPE a)))
      balance_black balance_black_v := by exact _root_.Aux.MCUPartB.c_balance a

/- HOL4: [EqualityType a]
⊢ (LIST_TYPE (PAIR_TYPE a a) --> a --> a --> BOOL) alphavars alphavars_v -/
theorem alphavars_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a →
    Arrow (LIST_TYPE (PAIR_TYPE a a)) (Arrow a (Arrow a BOOL)) alphavars alphavars_v := by
  exact fun ha => _root_.Aux.MCUPartB.toArr3 fun l x y => _root_.Aux.MCUPartB.alphavars_ap a ha x y l

end ml_pmatch_demo
