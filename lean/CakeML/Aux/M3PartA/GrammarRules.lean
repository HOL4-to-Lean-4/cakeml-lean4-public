import CakeML.Semantics.Gram
import CakeML.Aux.M3PartA.Updates

noncomputable section
namespace Aux.M3PartA
open HOL gram grammar

set_option maxHeartbeats 8000000 in
theorem grammar_rules :
    FAPPLY cmlG.rules (gram.mkNT gram.nV) =
      UNION
        (fun elt =>
          ∃ s,
            elt = [gram.TK (tokens.AlphaT s)] ∧
              s ∉
                  LIST_TO_SET
                    [(mlstring.mlit "before"), (mlstring.mlit "div"), (mlstring.mlit "mod"),
                      (mlstring.mlit "o")] ∧
                s ≠ (mlstring.mlit "") ∧ ¬isUpper (mlstring.strsub s 0))
        (fun elt => ∃ s, elt = [gram.TK (tokens.SymbolT s)] ∧ gram.validPrefixSym (mlstring.explode s)) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nUQTyOp) =
      UNION (fun elt => ∃ m, elt = [gram.TK (tokens.AlphaT m)] ∧ True)
        (fun elt => ∃ m, elt = [gram.TK (tokens.SymbolT m)] ∧ True) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nUQConstructorName) =
      (fun elt =>
        ∃ s, elt = [gram.TK (tokens.AlphaT s)] ∧ s ≠ (mlstring.mlit "") ∧ isUpper (mlstring.strsub s 0)) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nTyvarN) = (fun elt => ∃ m, elt = [gram.TK (tokens.TyvarT m)] ∧ True) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nTypeName) =
      INSERT [gram.NN gram.nUQTyOp]
        (INSERT [gram.TK tokens.LparT, gram.NN gram.nTyVarList, gram.TK tokens.RparT, gram.NN gram.nUQTyOp]
          (fun elt => ∃ m, elt = [gram.TK (tokens.TyvarT m), gram.NN gram.nUQTyOp] ∧ True)) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nTypeList2) =
      LIST_TO_SET [[gram.NN gram.nType, gram.TK tokens.CommaT, gram.NN gram.nTypeList1]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nTypeList1) =
      LIST_TO_SET [[gram.NN gram.nType], [gram.NN gram.nType, gram.TK tokens.CommaT, gram.NN gram.nTypeList1]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nTypeDec) =
      LIST_TO_SET [[gram.TK tokens.DatatypeT, gram.NN gram.nDtypeDecls]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nTypeAbbrevDec) =
      LIST_TO_SET [[gram.TK tokens.TypeT, gram.NN gram.nTypeName, gram.TK tokens.EqualsT, gram.NN gram.nType]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nType) =
      LIST_TO_SET [[gram.NN gram.nPType], [gram.NN gram.nPType, gram.TK tokens.ArrowT, gram.NN gram.nType]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nTyVarList) =
      LIST_TO_SET
        [[gram.NN gram.nTyvarN], [gram.NN gram.nTyVarList, gram.TK tokens.CommaT, gram.NN gram.nTyvarN]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nTyOp) =
      INSERT [gram.NN gram.nUQTyOp] (fun elt => ∃ p m, elt = [gram.TK (tokens.LongidT p m)] ∧ True) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nTopLevelDecs) =
      LIST_TO_SET
        [[gram.NN gram.nE, gram.TK tokens.SemicolonT, gram.NN gram.nTopLevelDecs],
          [gram.NN gram.nDecl, gram.NN gram.nNonETopLevelDecs],
          [gram.TK tokens.SemicolonT, gram.NN gram.nTopLevelDecs], []] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nTbaseList) =
      LIST_TO_SET [[], [gram.NN gram.nPTbase, gram.NN gram.nTbaseList]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nTbase) =
      UNION
        (UNION
          (UNION (fun elt => ∃ m, elt = [gram.TK (tokens.TyvarT m)] ∧ True)
            (LIST_TO_SET [[gram.NN gram.nTyOp]]))
          (LIST_TO_SET
            [[gram.TK tokens.LparT, gram.NN gram.nTypeList2, gram.TK tokens.RparT, gram.NN gram.nTyOp]]))
        (LIST_TO_SET [[gram.TK tokens.LparT, gram.NN gram.nType, gram.TK tokens.RparT]]) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nStructure) =
      LIST_TO_SET
        [[gram.TK tokens.StructureT, gram.NN gram.nStructName, gram.NN gram.nOptionalSignatureAscription,
            gram.TK tokens.EqualsT, gram.TK tokens.StructT, gram.NN gram.nDecls, gram.TK tokens.EndT]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nStructName) =
      (fun elt => ∃ s, elt = [gram.TK (tokens.AlphaT s)] ∧ s ≠ (mlstring.mlit "")) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nSpecLineList) =
      LIST_TO_SET
        [[gram.NN gram.nSpecLine, gram.NN gram.nSpecLineList],
          [gram.TK tokens.SemicolonT, gram.NN gram.nSpecLineList], []] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nSpecLine) =
      LIST_TO_SET
        [[gram.TK tokens.ValT, gram.NN gram.nV, gram.TK tokens.ColonT, gram.NN gram.nType],
          [gram.TK tokens.TypeT, gram.NN gram.nTypeName, gram.NN gram.nOptTypEqn],
          [gram.TK tokens.ExceptionT, gram.NN gram.nDconstructor], [gram.NN gram.nTypeDec]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nSignatureValue) =
      LIST_TO_SET [[gram.TK tokens.SigT, gram.NN gram.nSpecLineList, gram.TK tokens.EndT]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nRelOps) =
      UNION (fun elt => ∃ s, elt = [gram.TK (tokens.SymbolT s)] ∧ gram.validRelSym (mlstring.explode s))
        (LIST_TO_SET [[gram.TK tokens.EqualsT]]) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPtuple) =
      LIST_TO_SET
        [[gram.TK tokens.LparT, gram.TK tokens.RparT],
          [gram.TK tokens.LparT, gram.NN gram.nPatternList, gram.TK tokens.RparT]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPcons) =
      LIST_TO_SET
        [[gram.NN gram.nPapp, gram.TK (tokens.SymbolT (mlstring.mlit "::")), gram.NN gram.nPcons],
          [gram.NN gram.nPapp]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPbaseList1) =
      LIST_TO_SET [[gram.NN gram.nPbase], [gram.NN gram.nPbase, gram.NN gram.nPbaseList1]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPbase) =
      INSERT [gram.NN gram.nV] (INSERT [gram.NN gram.nConstructorName]
        (UNION
          (UNION
            (UNION
              (UNION
                (UNION
                  (UNION
                    (UNION (fun elt => ∃ i, elt = [gram.TK (tokens.IntT i)] ∧ True)
                      (fun elt => ∃ m, elt = [gram.TK (tokens.StringT m)] ∧ True))
                    (fun elt => ∃ c, elt = [gram.TK (tokens.CharT c)] ∧ True))
                  (LIST_TO_SET [[gram.NN gram.nPtuple]]))
                (LIST_TO_SET [[gram.TK tokens.UnderbarT]]))
              (LIST_TO_SET [[gram.TK tokens.LbrackT, gram.TK tokens.RbrackT]]))
            (LIST_TO_SET [[gram.TK tokens.LbrackT, gram.NN gram.nPatternList, gram.TK tokens.RbrackT]]))
          (LIST_TO_SET [[gram.TK tokens.OpT, gram.NN gram.nOpID]]))) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPatternList) =
      LIST_TO_SET
        [[gram.NN gram.nPattern], [gram.NN gram.nPattern, gram.TK tokens.CommaT, gram.NN gram.nPatternList]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPattern) =
      LIST_TO_SET [[gram.NN gram.nPas], [gram.NN gram.nPas, gram.TK tokens.ColonT, gram.NN gram.nType]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPas) =
      LIST_TO_SET [[gram.NN gram.nV, gram.TK tokens.AsT, gram.NN gram.nPcons], [gram.NN gram.nPcons]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPapp) =
      LIST_TO_SET [[gram.NN gram.nPConApp, gram.NN gram.nPbase], [gram.NN gram.nPbase]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPType) =
      LIST_TO_SET [[gram.NN gram.nDType, gram.TK tokens.StarT, gram.NN gram.nPType], [gram.NN gram.nDType]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPTbase) =
      UNION
        (UNION (fun elt => ∃ m, elt = [gram.TK (tokens.TyvarT m)] ∧ True) (LIST_TO_SET [[gram.NN gram.nTyOp]]))
        (LIST_TO_SET [[gram.TK tokens.LparT, gram.NN gram.nType, gram.TK tokens.RparT]]) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPEsfx) =
      LIST_TO_SET [[], [gram.TK tokens.HandleT, gram.NN gram.nPEs], [gram.TK tokens.BarT, gram.NN gram.nPEs]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPEs) =
      LIST_TO_SET [[gram.NN gram.nPattern, gram.TK tokens.DarrowT, gram.NN gram.nPE]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPE) =
      LIST_TO_SET
        [[gram.TK tokens.CaseT, gram.NN gram.nE, gram.TK tokens.OfT, gram.NN gram.nPEs],
          [gram.TK tokens.IfT, gram.NN gram.nE, gram.TK tokens.ThenT, gram.NN gram.nE, gram.TK tokens.ElseT,
            gram.NN gram.nPE],
          [gram.TK tokens.FnT, gram.NN gram.nPattern, gram.TK tokens.DarrowT, gram.NN gram.nE],
          [gram.TK tokens.RaiseT, gram.NN gram.nPE], [gram.NN gram.nElogicOR, gram.NN gram.nPEsfx]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nPConApp) =
      LIST_TO_SET [[gram.NN gram.nConstructorName], [gram.NN gram.nPConApp, gram.NN gram.nPbase]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nOptionalSignatureAscription) =
      LIST_TO_SET [[gram.TK tokens.SealT, gram.NN gram.nSignatureValue], []] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nOptTypEqn) =
      LIST_TO_SET [[gram.TK tokens.EqualsT, gram.NN gram.nType], []] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nOpID) =
      UNION
        (UNION
          (UNION
            (UNION (fun elt => ∃ str s, elt = [gram.TK (tokens.LongidT str s)] ∧ s ≠ (mlstring.mlit ""))
              (fun elt => ∃ s, elt = [gram.TK (tokens.AlphaT s)] ∧ s ≠ (mlstring.mlit "")))
            (fun elt => ∃ s, elt = [gram.TK (tokens.SymbolT s)] ∧ s ≠ (mlstring.mlit "")))
          (LIST_TO_SET [[gram.TK tokens.StarT]]))
        (LIST_TO_SET [[gram.TK tokens.EqualsT]]) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nNonETopLevelDecs) =
      LIST_TO_SET
        [[gram.NN gram.nDecl, gram.NN gram.nNonETopLevelDecs],
          [gram.TK tokens.SemicolonT, gram.NN gram.nTopLevelDecs], []] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nMultOps) =
      INSERT [gram.TK (tokens.AlphaT (mlstring.mlit "div"))]
        (INSERT [gram.TK (tokens.AlphaT (mlstring.mlit "mod"))] (INSERT [gram.TK tokens.StarT]
          (fun elt => ∃ s, elt = [gram.TK (tokens.SymbolT s)] ∧ gram.validMultSym (mlstring.explode s)))) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nModPath) =
      INSERT [gram.NN gram.nStructName]
        (fun elt =>
          ∃ path s, elt = [gram.TK (tokens.LongidT path s)] ∧ gram.validModPath path ∧ gram.validModName s) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nListOps) =
      (fun elt => ∃ s, elt = [gram.TK (tokens.SymbolT s)] ∧ gram.validListSym (mlstring.explode s)) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nLetDecs) =
      LIST_TO_SET
        [[gram.NN gram.nLetDec, gram.NN gram.nLetDecs], [gram.TK tokens.SemicolonT, gram.NN gram.nLetDecs], []] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nLetDec) =
      LIST_TO_SET
        [[gram.TK tokens.ValT, gram.NN gram.nPattern, gram.TK tokens.EqualsT, gram.NN gram.nE],
          [gram.TK tokens.FunT, gram.NN gram.nAndFDecls], [gram.TK tokens.OpenT, gram.NN gram.nModPath]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nFQV) =
      INSERT [gram.NN gram.nV]
        (fun elt =>
          ∃ str s,
            elt = [gram.TK (tokens.LongidT str s)] ∧
              s ≠ (mlstring.mlit "") ∧ (isAlpha (mlstring.strsub s 0) → ¬isUpper (mlstring.strsub s 0))) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nFDecl) =
      LIST_TO_SET
        [[gram.NN gram.nV, gram.NN gram.nPbaseList1, gram.TK tokens.EqualsT, gram.NN gram.nE],
          [gram.NN gram.nV, gram.NN gram.nPbaseList1, gram.TK tokens.ColonT, gram.NN gram.nType,
            gram.TK tokens.EqualsT, gram.NN gram.nE]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nEtyped) =
      LIST_TO_SET [[gram.NN gram.nEbefore], [gram.NN gram.nEbefore, gram.TK tokens.ColonT, gram.NN gram.nType]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nEtuple) =
      LIST_TO_SET [[gram.TK tokens.LparT, gram.NN gram.nElist2, gram.TK tokens.RparT]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nEseq) =
      LIST_TO_SET [[gram.NN gram.nE, gram.TK tokens.SemicolonT, gram.NN gram.nEseq], [gram.NN gram.nE]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nErel) =
      LIST_TO_SET [[gram.NN gram.nErel, gram.NN gram.nRelOps, gram.NN gram.nElistop], [gram.NN gram.nElistop]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nEmult) =
      LIST_TO_SET [[gram.NN gram.nEmult, gram.NN gram.nMultOps, gram.NN gram.nEapp], [gram.NN gram.nEapp]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nElogicOR) =
      LIST_TO_SET
        [[gram.NN gram.nElogicOR, gram.TK tokens.OrelseT, gram.NN gram.nElogicAND], [gram.NN gram.nElogicAND]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nElogicAND) =
      LIST_TO_SET
        [[gram.NN gram.nElogicAND, gram.TK tokens.AndalsoT, gram.NN gram.nEtyped], [gram.NN gram.nEtyped]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nEliteral) =
      UNION
        (UNION
          (UNION
            (UNION (fun elt => ∃ i, elt = [gram.TK (tokens.IntT i)] ∧ True)
              (fun elt => ∃ c, elt = [gram.TK (tokens.CharT c)] ∧ True))
            (fun elt => ∃ m, elt = [gram.TK (tokens.StringT m)] ∧ True))
          (fun elt => ∃ n, elt = [gram.TK (tokens.WordT n)] ∧ True))
        (fun elt => ∃ m, elt = [gram.TK (tokens.FFIT m)] ∧ True) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nElistop) =
      LIST_TO_SET [[gram.NN gram.nEadd, gram.NN gram.nListOps, gram.NN gram.nElistop], [gram.NN gram.nEadd]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nElist2) =
      LIST_TO_SET [[gram.NN gram.nE, gram.TK tokens.CommaT, gram.NN gram.nElist1]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nElist1) =
      LIST_TO_SET [[gram.NN gram.nE], [gram.NN gram.nE, gram.TK tokens.CommaT, gram.NN gram.nElist1]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nEhandle) =
      LIST_TO_SET
        [[gram.NN gram.nElogicOR], [gram.NN gram.nElogicOR, gram.TK tokens.HandleT, gram.NN gram.nPEs]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nEcomp) =
      LIST_TO_SET [[gram.NN gram.nEcomp, gram.NN gram.nCompOps, gram.NN gram.nErel], [gram.NN gram.nErel]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nEbefore) =
      LIST_TO_SET
        [[gram.NN gram.nEbefore, gram.TK (tokens.AlphaT (mlstring.mlit "before")), gram.NN gram.nEcomp],
          [gram.NN gram.nEcomp]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nEbase) =
      LIST_TO_SET
        [[gram.TK tokens.LparT, gram.NN gram.nEseq, gram.TK tokens.RparT], [gram.NN gram.nEtuple],
          [gram.TK tokens.LparT, gram.TK tokens.RparT], [gram.NN gram.nFQV], [gram.NN gram.nConstructorName],
          [gram.NN gram.nEliteral],
          [gram.TK tokens.LetT, gram.NN gram.nLetDecs, gram.TK tokens.InT, gram.NN gram.nEseq,
            gram.TK tokens.EndT],
          [gram.TK tokens.LbrackT, gram.TK tokens.RbrackT],
          [gram.TK tokens.LbrackT, gram.NN gram.nElist1, gram.TK tokens.RbrackT],
          [gram.TK tokens.OpT, gram.NN gram.nOpID]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nEapp) =
      LIST_TO_SET [[gram.NN gram.nEapp, gram.NN gram.nEbase], [gram.NN gram.nEbase]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nEadd) =
      LIST_TO_SET [[gram.NN gram.nEadd, gram.NN gram.nAddOps, gram.NN gram.nEmult], [gram.NN gram.nEmult]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nE) =
      LIST_TO_SET
        [[gram.TK tokens.IfT, gram.NN gram.nE, gram.TK tokens.ThenT, gram.NN gram.nE, gram.TK tokens.ElseT,
            gram.NN gram.nE],
          [gram.TK tokens.CaseT, gram.NN gram.nE, gram.TK tokens.OfT, gram.NN gram.nPEs],
          [gram.TK tokens.FnT, gram.NN gram.nPattern, gram.TK tokens.DarrowT, gram.NN gram.nE],
          [gram.TK tokens.RaiseT, gram.NN gram.nE], [gram.NN gram.nEhandle]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nDtypeDecls) =
      LIST_TO_SET
        [[gram.NN gram.nDtypeDecl], [gram.NN gram.nDtypeDecls, gram.TK tokens.AndT, gram.NN gram.nDtypeDecl]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nDtypeDecl) =
      LIST_TO_SET [[gram.NN gram.nTypeName, gram.TK tokens.EqualsT, gram.NN gram.nDtypeCons]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nDtypeCons) =
      LIST_TO_SET
        [[gram.NN gram.nDconstructor],
          [gram.NN gram.nDtypeCons, gram.TK tokens.BarT, gram.NN gram.nDconstructor]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nDecls) =
      LIST_TO_SET
        [[gram.NN gram.nDecl, gram.NN gram.nDecls], [gram.TK tokens.SemicolonT, gram.NN gram.nDecls], []] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nDecl) =
      LIST_TO_SET
        [[gram.TK tokens.ValT, gram.NN gram.nPattern, gram.TK tokens.EqualsT, gram.NN gram.nE],
          [gram.TK tokens.FunT, gram.NN gram.nAndFDecls], [gram.NN gram.nTypeDec],
          [gram.TK tokens.ExceptionT, gram.NN gram.nDconstructor], [gram.NN gram.nTypeAbbrevDec],
          [gram.TK tokens.LocalT, gram.NN gram.nDecls, gram.TK tokens.InT, gram.NN gram.nDecls,
            gram.TK tokens.EndT],
          [gram.NN gram.nStructure], [gram.TK tokens.OpenT, gram.NN gram.nModPath]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nDconstructor) =
      LIST_TO_SET [[gram.NN gram.nUQConstructorName, gram.NN gram.nTbaseList]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nDType) =
      LIST_TO_SET [[gram.NN gram.nDType, gram.NN gram.nTyOp], [gram.NN gram.nTbase]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nConstructorName) =
      INSERT [gram.NN gram.nUQConstructorName]
        (fun elt =>
          ∃ str s,
            elt = [gram.TK (tokens.LongidT str s)] ∧
              s ≠ (mlstring.mlit "") ∧ isAlpha (mlstring.strsub s 0) ∧ isUpper (mlstring.strsub s 0)) ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nCompOps) =
      LIST_TO_SET
        [[gram.TK (tokens.AlphaT (mlstring.mlit "o"))], [gram.TK (tokens.SymbolT (mlstring.mlit ":="))]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nAndFDecls) =
      LIST_TO_SET [[gram.NN gram.nFDecl], [gram.NN gram.nAndFDecls, gram.TK tokens.AndT, gram.NN gram.nFDecl]] ∧
    FAPPLY cmlG.rules (gram.mkNT gram.nAddOps) =
      (fun elt => ∃ s, elt = [gram.TK (tokens.SymbolT s)] ∧ gram.validAddSym (mlstring.explode s)) := by
  repeat' apply And.intro
  all_goals refine Eq.trans (updated_value (v := ?_) (by rfl)) ?_
  all_goals first
    | rfl
    | funext x
      apply propext
      simp [UNION, INSERT, EMPTY, LIST_TO_SET, IN, show ∀ (y : mlstring.mlstring) (s : HOL.set mlstring.mlstring), (y ∈ s) = s y from fun _ _ => rfl, or_assoc, or_comm, or_left_comm]

end Aux.M3PartA
end
