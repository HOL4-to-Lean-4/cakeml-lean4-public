import CakeML.Aux.M16PartZ.Syntax

noncomputable section
namespace Aux.M16PartZ
open HOL semanticPrimitives std_prelude AstProg
open ml_translator hiding Eq And
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

mutual

theorem goodEXP (x : ast.exp) : Good EXP_v EXP_TYPE x := by
  cases x
  case' Raise x0 =>
    have h0 := (goodEXP x0).rules
  case' Handle x0 x1 =>
    have h0 := (goodEXP x0).rules
    have h1 := (goodPes x1).rules
  case' Lit x0 =>
    have h0 := (goodLIT x0).rules
  case' Con x0 x1 =>
    have h0 := (goodOption goodID x0).rules
    have h1 := (goodExps x1).rules
  case' Ident x0 =>
    have h0 := (goodID x0).rules
  case' Fun x0 x1 =>
    have h0 := (goodSTRING x0).rules
    have h1 := (goodEXP x1).rules
  case' App x0 x1 =>
    have h0 := (goodOP x0).rules
    have h1 := (goodExps x1).rules
  case' Log x0 x1 x2 =>
    have h0 := (goodLOP x0).rules
    have h1 := (goodEXP x1).rules
    have h2 := (goodEXP x2).rules
  case' If x0 x1 x2 =>
    have h0 := (goodEXP x0).rules
    have h1 := (goodEXP x1).rules
    have h2 := (goodEXP x2).rules
  case' Mat x0 x1 =>
    have h0 := (goodEXP x0).rules
    have h1 := (goodPes x1).rules
  case' Let x0 x1 x2 =>
    have h0 := (goodOption goodSTRING x0).rules
    have h1 := (goodEXP x1).rules
    have h2 := (goodEXP x2).rules
  case' Letrec x0 x1 =>
    have h0 := (goodFuns x0).rules
    have h1 := (goodEXP x1).rules
  case' Tannot x0 x1 =>
    have h0 := (goodEXP x0).rules
    have h1 := (goodAST_T x1).rules
  case' Lannot x0 x1 =>
    have h0 := (goodEXP x0).rules
    have h1 := (goodLOCS x1).rules
  case' Open x0 x1 =>
    have h0 := (goodList goodSTRING x0).rules
    have h1 := (goodEXP x1).rules
  case' Assert x0 x1 =>
    have h0 := (goodEXP x0).rules
    have h1 := (goodSHAPE_ASSERT x1).rules
  all_goals
    constructor
    · simp [EXP_v, EXP_TYPE, *]
      all_goals
        intro u
        constructor
        · grind only
        · intro e
          repeat' first | apply Exists.intro | apply And.intro | exact e | rfl
    · simp [EXP_v, no_closures, *]
    · intro y; cases y <;> simp [EXP_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

theorem goodPes (x : List (ast.pat × ast.exp)) : Good EXP_v_aux_1 AstProg.Aux.EXP_TYPE_pes x := by
  cases x
  case' nil =>
    skip
  case' cons x0 x1 =>
    have h0 := (goodPe x0).rules
    have h1 := (goodPes x1).rules
  all_goals
    constructor
    · simp [EXP_v_aux_1, AstProg.Aux.EXP_TYPE_pes, *]
    · simp [EXP_v_aux_1, no_closures, *]
    · intro y; cases y <;> simp [EXP_v_aux_1, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

theorem goodPe (x : ast.pat × ast.exp) : Good EXP_v_aux_2 AstProg.Aux.EXP_TYPE_pe x := by
  cases x
  case' mk x0 x1 =>
    have h0 := (goodPAT x0).rules
    have h1 := (goodEXP x1).rules
  all_goals
    constructor
    · simp [EXP_v_aux_2, AstProg.Aux.EXP_TYPE_pe, *]
    · simp [EXP_v_aux_2, no_closures, *]
    · intro y; cases y <;> simp [EXP_v_aux_2, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

theorem goodExps (x : List ast.exp) : Good EXP_v_aux_3 AstProg.Aux.EXP_TYPE_list x := by
  cases x
  case' nil =>
    skip
  case' cons x0 x1 =>
    have h0 := (goodEXP x0).rules
    have h1 := (goodExps x1).rules
  all_goals
    constructor
    · simp [EXP_v_aux_3, AstProg.Aux.EXP_TYPE_list, *]
    · simp [EXP_v_aux_3, no_closures, *]
    · intro y; cases y <;> simp [EXP_v_aux_3, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

theorem goodFuns (x : List (mlstring.mlstring × mlstring.mlstring × ast.exp)) : Good EXP_v_aux_4 AstProg.Aux.EXP_TYPE_funs x := by
  cases x
  case' nil =>
    skip
  case' cons x0 x1 =>
    have h0 := (goodFun x0).rules
    have h1 := (goodFuns x1).rules
  all_goals
    constructor
    · simp [EXP_v_aux_4, AstProg.Aux.EXP_TYPE_funs, *]
    · simp [EXP_v_aux_4, no_closures, *]
    · intro y; cases y <;> simp [EXP_v_aux_4, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

theorem goodFun (x : mlstring.mlstring × mlstring.mlstring × ast.exp) : Good EXP_v_aux_5 AstProg.Aux.EXP_TYPE_fun x := by
  cases x
  case' mk x0 x1 =>
    have h0 := (goodSTRING x0).rules
    have h1 := (goodArg x1).rules
  all_goals
    constructor
    · simp [EXP_v_aux_5, AstProg.Aux.EXP_TYPE_fun, *]
    · simp [EXP_v_aux_5, no_closures, *]
    · intro y; cases y <;> simp [EXP_v_aux_5, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

theorem goodArg (x : mlstring.mlstring × ast.exp) : Good EXP_v_aux_6 AstProg.Aux.EXP_TYPE_arg x := by
  cases x
  case' mk x0 x1 =>
    have h0 := (goodSTRING x0).rules
    have h1 := (goodEXP x1).rules
  all_goals
    constructor
    · simp [EXP_v_aux_6, AstProg.Aux.EXP_TYPE_arg, *]
    · simp [EXP_v_aux_6, no_closures, *]
    · intro y; cases y <;> simp [EXP_v_aux_6, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

end

mutual

theorem goodDEC (x : ast.dec) : Good DEC_v DEC_TYPE x := by
  cases x
  case' Dlet x0 x1 x2 =>
    have h0 := (goodLOCS x0).rules
    have h1 := (goodPAT x1).rules
    have h2 := (goodEXP x2).rules
  case' Dletrec x0 x1 =>
    have h0 := (goodLOCS x0).rules
    have h1 := (goodList (goodPair goodSTRING (goodPair goodSTRING goodEXP)) x1).rules
  case' Dtype x0 x1 =>
    have h0 := (goodLOCS x0).rules
    have h1 := (goodList (goodPair (goodList goodSTRING) (goodPair goodSTRING (goodList (goodPair goodSTRING (goodList goodAST_T))))) x1).rules
  case' Dtabbrev x0 x1 x2 x3 =>
    have h0 := (goodLOCS x0).rules
    have h1 := (goodList goodSTRING x1).rules
    have h2 := (goodSTRING x2).rules
    have h3 := (goodAST_T x3).rules
  case' Dexn x0 x1 x2 =>
    have h0 := (goodLOCS x0).rules
    have h1 := (goodSTRING x1).rules
    have h2 := (goodList goodAST_T x2).rules
  case' Dmod x0 x1 =>
    have h0 := (goodSTRING x0).rules
    have h1 := (goodDECList x1).rules
  case' Dlocal x0 x1 =>
    have h0 := (goodDECList x0).rules
    have h1 := (goodDECList x1).rules
  case' Denv x0 =>
    have h0 := (goodSTRING x0).rules
  case' Dopen x0 x1 =>
    have h0 := (goodLOCS x0).rules
    have h1 := (goodList goodSTRING x1).rules
  all_goals
    constructor
    · simp [DEC_v, DEC_TYPE, *]
      all_goals
        intro u
        constructor
        · grind only
        · intro e
          repeat' first | apply Exists.intro | apply And.intro | exact e | rfl
    · simp [DEC_v, no_closures, *]
    · intro y; cases y <;> simp [DEC_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

theorem goodDECList (x : List ast.dec) : Good DEC_v_aux_1 AstProg.Aux.DEC_TYPE_list x := by
  cases x
  case' nil =>
    skip
  case' cons x0 x1 =>
    have h0 := (goodDEC x0).rules
    have h1 := (goodDECList x1).rules
  all_goals
    constructor
    · simp [DEC_v_aux_1, AstProg.Aux.DEC_TYPE_list, *]
    · simp [DEC_v_aux_1, no_closures, *]
    · intro y; cases y <;> simp [DEC_v_aux_1, no_closures, types_match, types_match_list, ctor_same_type, same_type, *]
termination_by structural x

end

end Aux.M16PartZ
