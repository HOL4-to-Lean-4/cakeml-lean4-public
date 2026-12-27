import CakeML.Aux.M16PartZ.Ops

noncomputable section
namespace Aux.M16PartZ
open HOL semanticPrimitives std_prelude AstProg
open ml_translator hiding Eq And
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem Good.rules {α : Type} {f : α → v} {R : α → v → Prop} {x : α} (h : Good f R x) :
    (∀ u, R x u ↔ u = f x) ∧ no_closures (f x) ∧
    (∀ y, f x = f y ↔ x = y) ∧ (∀ y, types_match (f x) (f y)) :=
  ⟨h.graph, h.closed, h.eq, h.matches⟩

theorem goodID (x : «namespace».id mlstring.mlstring mlstring.mlstring) : Good (ID_v STRING_v STRING_v) (ID_TYPE STRING_TYPE STRING_TYPE) x := by
  cases x
  case' Short x0 =>
    have h0 := (goodSTRING x0).rules
  case' Long x0 x1 =>
    have h0 := (goodSTRING x0).rules
    have h1 := (goodID x1).rules
  all_goals
    constructor
    · simp [ID_v, ID_TYPE, *]
    · simp [ID_v, no_closures, *]
    · intro y; cases y <;> simp [ID_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

mutual

theorem goodAST_T (x : ast.ast_t) : Good AST_T_v AST_T_TYPE x := by
  cases x
  case' Atvar x0 =>
    have h0 := (goodSTRING x0).rules
  case' Atfun x0 x1 =>
    have h0 := (goodAST_T x0).rules
    have h1 := (goodAST_T x1).rules
  case' Attup x0 =>
    have h0 := (goodAST_TList x0).rules
  case' Atapp x0 x1 =>
    have h0 := (goodAST_TList x0).rules
    have h1 := (goodID x1).rules
  all_goals
    constructor
    · simp [AST_T_v, AST_T_TYPE, *]
    · simp [AST_T_v, no_closures, *]
    · intro y; cases y <;> simp [AST_T_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

theorem goodAST_TList (x : List ast.ast_t) : Good AST_T_v_aux_1 AstProg.Aux.AST_T_TYPE_list x := by
  cases x
  case' nil =>
    skip
  case' cons x0 x1 =>
    have h0 := (goodAST_T x0).rules
    have h1 := (goodAST_TList x1).rules
  all_goals
    constructor
    · simp [AST_T_v_aux_1, AstProg.Aux.AST_T_TYPE_list, *]
    · simp [AST_T_v_aux_1, no_closures, *]
    · intro y; cases y <;> simp [AST_T_v_aux_1, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

end

mutual

theorem goodPAT (x : ast.pat) : Good PAT_v PAT_TYPE x := by
  cases x
  case' Pany =>
    skip
  case' Pvar x0 =>
    have h0 := (goodSTRING x0).rules
  case' Plit x0 =>
    have h0 := (goodLIT x0).rules
  case' Pcon x0 x1 =>
    have h0 := (goodOption goodID x0).rules
    have h1 := (goodPATList x1).rules
  case' Pref x0 =>
    have h0 := (goodPAT x0).rules
  case' Pas x0 x1 =>
    have h0 := (goodPAT x0).rules
    have h1 := (goodSTRING x1).rules
  case' Ptannot x0 x1 =>
    have h0 := (goodPAT x0).rules
    have h1 := (goodAST_T x1).rules
  all_goals
    constructor
    · simp [PAT_v, PAT_TYPE, *]
    · simp [PAT_v, no_closures, *]
    · intro y; cases y <;> simp [PAT_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

theorem goodPATList (x : List ast.pat) : Good PAT_v_aux_1 AstProg.Aux.PAT_TYPE_list x := by
  cases x
  case' nil =>
    skip
  case' cons x0 x1 =>
    have h0 := (goodPAT x0).rules
    have h1 := (goodPATList x1).rules
  all_goals
    constructor
    · simp [PAT_v_aux_1, AstProg.Aux.PAT_TYPE_list, *]
    · simp [PAT_v_aux_1, no_closures, *]
    · intro y; cases y <;> simp [PAT_v_aux_1, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

end

mutual

theorem goodSHAPE_ASSERT (x : ast.shape_assert) : Good SHAPE_ASSERT_v SHAPE_ASSERT_TYPE x := by
  cases x
  case' AnyA =>
    skip
  case' PrimA x0 =>
    have h0 := (goodPRIM_TYPE x0).rules
  case' ConsA x0 =>
    have h0 := (goodID x0).rules
  case' TupleA x0 =>
    have h0 := (goodSHAPE_ASSERTList x0).rules
  case' ListA x0 =>
    have h0 := (goodSHAPE_ASSERT x0).rules
  all_goals
    constructor
    · simp [SHAPE_ASSERT_v, SHAPE_ASSERT_TYPE, *]
    · simp [SHAPE_ASSERT_v, no_closures, *]
    · intro y; cases y <;> simp [SHAPE_ASSERT_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

theorem goodSHAPE_ASSERTList (x : List ast.shape_assert) : Good SHAPE_ASSERT_v_aux_1 AstProg.Aux.SHAPE_ASSERT_TYPE_list x := by
  cases x
  case' nil =>
    skip
  case' cons x0 x1 =>
    have h0 := (goodSHAPE_ASSERT x0).rules
    have h1 := (goodSHAPE_ASSERTList x1).rules
  all_goals
    constructor
    · simp [SHAPE_ASSERT_v_aux_1, AstProg.Aux.SHAPE_ASSERT_TYPE_list, *]
    · simp [SHAPE_ASSERT_v_aux_1, no_closures, *]
    · intro y; cases y <;> simp [SHAPE_ASSERT_v_aux_1, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

end

end Aux.M16PartZ
