import CakeML.Semantics.Gram
import CakeML.Aux.M3PartA.Derivations
import CakeML.Aux.M3PartA.GrammarRules
import CakeML.Prelude.NTproperties

noncomputable section
open Classical

namespace gramProps
open HOL gram grammar

/- HOL4: NT_rank N =
    case N of
      | INR _ => 0n
      | INL n =>
        if n = nElist1                 then 16
        else if n = nEseq              then 16
        else if n = nTopLevelDecs      then 16
        else if n = nElist2            then 16
        else if n = nE                 then 15
        else if n = nEhandle           then 14
        else if n = nPE                then 14
        else if n = nElogicOR          then 13
        else if n = nElogicAND         then 12
        else if n = nEtyped            then 11
        else if n = nEbefore           then 10
        else if n = nEcomp             then  9
        else if n = nErel              then  8
        else if n = nElistop           then  7
        else if n = nEadd              then  6
        else if n = nEmult             then  5
        else if n = nEapp              then  4
        else if n = nEbase             then  3
        else if n = nFQV               then  2
        else if n = nV                 then  1
        else if n = nDtypeCons         then  3
        else if n = nDconstructor      then  2
        else if n = nConstructorName   then  2
        else if n = nUQConstructorName then  1
        else if n = nModPath           then  1
        else if n = nTypeList2         then  8
        else if n = nTypeList1         then  7
        else if n = nType              then  6
        else if n = nPType             then  5
        else if n = nDType             then  4
        else if n = nTbaseList         then  4
        else if n = nPTbase            then  3
        else if n = nTbase             then  3
        else if n = nTyOp              then  2
        else if n = nTypeName          then  2
        else if n = nUQTyOp            then  1
        else if n = nNonETopLevelDecs  then  4
        else if n = nDecls             then  3
        else if n = nStructure         then  1
        else if n = nDecl              then  2
        else if n = nTypeDec           then  1
        else if n = nSpecLineList      then  3
        else if n = nSpecLine          then  2
        else if n = nPtuple            then  2
        else if n = nPbase             then  3
        else if n = nPbaseList1        then  4
        else if n = nPapp              then  4
        else if n = nPcons             then  5
        else if n = nPas               then  6
        else if n = nPattern           then  7
        else if n = nPatternList       then  8
        else if n = nPEs               then  9
        else if n = nLetDecs           then  2
        else if n = nLetDec            then  1
        else if n = nDtypeDecl         then  3
        else if n = nAndFDecls         then  3
        else if n = nFDecl             then  2
        else if n = nTyVarList         then  2
        else if n = nTyvarN            then  1
        else                                 0 -/
def NT_rank {α : Type} : Sum MMLnonT α → Nat
  | .inl .nElist1 => 16
  | .inl .nEseq => 16
  | .inl .nTopLevelDecs => 16
  | .inl .nElist2 => 16
  | .inl .nE => 15
  | .inl .nEhandle => 14
  | .inl .nPE => 14
  | .inl .nElogicOR => 13
  | .inl .nElogicAND => 12
  | .inl .nEtyped => 11
  | .inl .nEbefore => 10
  | .inl .nEcomp => 9
  | .inl .nErel => 8
  | .inl .nElistop => 7
  | .inl .nEadd => 6
  | .inl .nEmult => 5
  | .inl .nEapp => 4
  | .inl .nEbase => 3
  | .inl .nFQV => 2
  | .inl .nV => 1
  | .inl .nDtypeCons => 3
  | .inl .nDconstructor => 2
  | .inl .nConstructorName => 2
  | .inl .nUQConstructorName => 1
  | .inl .nModPath => 1
  | .inl .nTypeList2 => 8
  | .inl .nTypeList1 => 7
  | .inl .nType => 6
  | .inl .nPType => 5
  | .inl .nDType => 4
  | .inl .nTbaseList => 4
  | .inl .nPTbase => 3
  | .inl .nTbase => 3
  | .inl .nTyOp => 2
  | .inl .nTypeName => 2
  | .inl .nUQTyOp => 1
  | .inl .nNonETopLevelDecs => 4
  | .inl .nDecls => 3
  | .inl .nStructure => 1
  | .inl .nDecl => 2
  | .inl .nTypeDec => 1
  | .inl .nSpecLineList => 3
  | .inl .nSpecLine => 2
  | .inl .nPtuple => 2
  | .inl .nPbase => 3
  | .inl .nPbaseList1 => 4
  | .inl .nPapp => 4
  | .inl .nPcons => 5
  | .inl .nPas => 6
  | .inl .nPattern => 7
  | .inl .nPatternList => 8
  | .inl .nPEs => 9
  | .inl .nLetDecs => 2
  | .inl .nLetDec => 1
  | .inl .nDtypeDecl => 3
  | .inl .nAndFDecls => 3
  | .inl .nFDecl => 2
  | .inl .nTyVarList => 2
  | .inl .nTyvarN => 1
  | _ => 0

/- HOL4: fringe_lengths G sf = { LENGTH i | derives G sf (MAP TOK i) } -/
def fringe_lengths (G : grammar α β) (sf : List (symbol α β)) : set Nat :=
  fun n => ∃ i : List α, derives G sf (i.map TOK) ∧ n = i.length

/- HOL4: cmlG.rules⟨mkNT nV⟩ =
  {[TK (AlphaT s)] | s ∉ {«before»; «div»; «mod»; «o»} ∧ s ≠ «» ∧ ¬isUpper (strsub s 0)} ∪
  {[TK (SymbolT s)] | validPrefixSym (explode s)} ∧
  cmlG.rules⟨mkNT nUQTyOp⟩ = {[TK (AlphaT m)] | T} ∪ {[TK (SymbolT m)] | T} ∧
  cmlG.rules⟨mkNT nUQConstructorName⟩ = {[TK (AlphaT s)] | s ≠ «» ∧ isUpper (strsub s 0)} ∧
  cmlG.rules⟨mkNT nTyvarN⟩ = {[TK (TyvarT m)] | T} ∧
  cmlG.rules⟨mkNT nTypeName⟩ =
  [NN nUQTyOp] INSERT [TK LparT; NN nTyVarList; TK RparT; NN nUQTyOp] INSERT {[TK (TyvarT m); NN nUQTyOp] | T} ∧
  cmlG.rules⟨mkNT nTypeList2⟩ = {[NN nType; TK CommaT; NN nTypeList1]} ∧
  cmlG.rules⟨mkNT nTypeList1⟩ = {[NN nType]; [NN nType; TK CommaT; NN nTypeList1]} ∧
  cmlG.rules⟨mkNT nTypeDec⟩ = {[TK DatatypeT; NN nDtypeDecls]} ∧
  cmlG.rules⟨mkNT nTypeAbbrevDec⟩ = {[TK TypeT; NN nTypeName; TK EqualsT; NN nType]} ∧
  cmlG.rules⟨mkNT nType⟩ = {[NN nPType]; [NN nPType; TK ArrowT; NN nType]} ∧
  cmlG.rules⟨mkNT nTyVarList⟩ = {[NN nTyvarN]; [NN nTyVarList; TK CommaT; NN nTyvarN]} ∧
  cmlG.rules⟨mkNT nTyOp⟩ = [NN nUQTyOp] INSERT {[TK (LongidT p m)] | T} ∧
  cmlG.rules⟨mkNT nTopLevelDecs⟩ =
  {[NN nE; TK SemicolonT; NN nTopLevelDecs]; [NN nDecl; NN nNonETopLevelDecs]; [TK SemicolonT; NN nTopLevelDecs]; []} ∧
  cmlG.rules⟨mkNT nTbaseList⟩ = {[]; [NN nPTbase; NN nTbaseList]} ∧
  cmlG.rules⟨mkNT nTbase⟩ =
  {[TK (TyvarT m)] | T} ∪ {[NN nTyOp]} ∪ {[TK LparT; NN nTypeList2; TK RparT; NN nTyOp]} ∪
  {[TK LparT; NN nType; TK RparT]} ∧
  cmlG.rules⟨mkNT nStructure⟩ =
  {[TK StructureT; NN nStructName; NN nOptionalSignatureAscription; TK EqualsT; TK StructT; NN nDecls; TK EndT]} ∧
  cmlG.rules⟨mkNT nStructName⟩ = {[TK (AlphaT s)] | s ≠ «»} ∧
  cmlG.rules⟨mkNT nSpecLineList⟩ = {[NN nSpecLine; NN nSpecLineList]; [TK SemicolonT; NN nSpecLineList]; []} ∧
  cmlG.rules⟨mkNT nSpecLine⟩ =
  {[TK ValT; NN nV; TK ColonT; NN nType]; [TK TypeT; NN nTypeName; NN nOptTypEqn]; [TK ExceptionT; NN nDconstructor];
   [NN nTypeDec]} ∧ cmlG.rules⟨mkNT nSignatureValue⟩ = {[TK SigT; NN nSpecLineList; TK EndT]} ∧
  cmlG.rules⟨mkNT nRelOps⟩ = {[TK (SymbolT s)] | validRelSym (explode s)} ∪ {[TK EqualsT]} ∧
  cmlG.rules⟨mkNT nPtuple⟩ = {[TK LparT; TK RparT]; [TK LparT; NN nPatternList; TK RparT]} ∧
  cmlG.rules⟨mkNT nPcons⟩ = {[NN nPapp; TK (SymbolT «::»); NN nPcons]; [NN nPapp]} ∧
  cmlG.rules⟨mkNT nPbaseList1⟩ = {[NN nPbase]; [NN nPbase; NN nPbaseList1]} ∧
  cmlG.rules⟨mkNT nPbase⟩ =
  [NN nV] INSERT [NN nConstructorName] INSERT
  {[TK (IntT i)] | T} ∪ {[TK (StringT m)] | T} ∪ {[TK (CharT c)] | T} ∪ {[NN nPtuple]} ∪ {[TK UnderbarT]} ∪
  {[TK LbrackT; TK RbrackT]} ∪ {[TK LbrackT; NN nPatternList; TK RbrackT]} ∪ {[TK OpT; NN nOpID]} ∧
  cmlG.rules⟨mkNT nPatternList⟩ = {[NN nPattern]; [NN nPattern; TK CommaT; NN nPatternList]} ∧
  cmlG.rules⟨mkNT nPattern⟩ = {[NN nPas]; [NN nPas; TK ColonT; NN nType]} ∧
  cmlG.rules⟨mkNT nPas⟩ = {[NN nV; TK AsT; NN nPcons]; [NN nPcons]} ∧
  cmlG.rules⟨mkNT nPapp⟩ = {[NN nPConApp; NN nPbase]; [NN nPbase]} ∧
  cmlG.rules⟨mkNT nPType⟩ = {[NN nDType; TK StarT; NN nPType]; [NN nDType]} ∧
  cmlG.rules⟨mkNT nPTbase⟩ = {[TK (TyvarT m)] | T} ∪ {[NN nTyOp]} ∪ {[TK LparT; NN nType; TK RparT]} ∧
  cmlG.rules⟨mkNT nPEsfx⟩ = {[]; [TK HandleT; NN nPEs]; [TK BarT; NN nPEs]} ∧
  cmlG.rules⟨mkNT nPEs⟩ = {[NN nPattern; TK DarrowT; NN nPE]} ∧
  cmlG.rules⟨mkNT nPE⟩ =
  {[TK CaseT; NN nE; TK OfT; NN nPEs]; [TK IfT; NN nE; TK ThenT; NN nE; TK ElseT; NN nPE];
   [TK FnT; NN nPattern; TK DarrowT; NN nE]; [TK RaiseT; NN nPE]; [NN nElogicOR; NN nPEsfx]} ∧
  cmlG.rules⟨mkNT nPConApp⟩ = {[NN nConstructorName]; [NN nPConApp; NN nPbase]} ∧
  cmlG.rules⟨mkNT nOptionalSignatureAscription⟩ = {[TK SealT; NN nSignatureValue]; []} ∧
  cmlG.rules⟨mkNT nOptTypEqn⟩ = {[TK EqualsT; NN nType]; []} ∧
  cmlG.rules⟨mkNT nOpID⟩ =
  {[TK (LongidT str s)] | (str,s) | s ≠ «»} ∪ {[TK (AlphaT s)] | s ≠ «»} ∪ {[TK (SymbolT s)] | s ≠ «»} ∪ {[TK StarT]} ∪
  {[TK EqualsT]} ∧
  cmlG.rules⟨mkNT nNonETopLevelDecs⟩ = {[NN nDecl; NN nNonETopLevelDecs]; [TK SemicolonT; NN nTopLevelDecs]; []} ∧
  cmlG.rules⟨mkNT nMultOps⟩ =
  [TK (AlphaT «div»)] INSERT [TK (AlphaT «mod»)] INSERT [TK StarT] INSERT {[TK (SymbolT s)] | validMultSym (explode s)} ∧
  cmlG.rules⟨mkNT nModPath⟩ = [NN nStructName] INSERT {[TK (LongidT path s)] | validModPath path ∧ validModName s} ∧
  cmlG.rules⟨mkNT nListOps⟩ = {[TK (SymbolT s)] | validListSym (explode s)} ∧
  cmlG.rules⟨mkNT nLetDecs⟩ = {[NN nLetDec; NN nLetDecs]; [TK SemicolonT; NN nLetDecs]; []} ∧
  cmlG.rules⟨mkNT nLetDec⟩ =
  {[TK ValT; NN nPattern; TK EqualsT; NN nE]; [TK FunT; NN nAndFDecls]; [TK OpenT; NN nModPath]} ∧
  cmlG.rules⟨mkNT nFQV⟩ =
  [NN nV] INSERT {[TK (LongidT str s)] | (str,s) | s ≠ «» ∧ (isAlpha (strsub s 0) ⇒ ¬isUpper (strsub s 0))} ∧
  cmlG.rules⟨mkNT nFDecl⟩ =
  {[NN nV; NN nPbaseList1; TK EqualsT; NN nE]; [NN nV; NN nPbaseList1; TK ColonT; NN nType; TK EqualsT; NN nE]} ∧
  cmlG.rules⟨mkNT nEtyped⟩ = {[NN nEbefore]; [NN nEbefore; TK ColonT; NN nType]} ∧
  cmlG.rules⟨mkNT nEtuple⟩ = {[TK LparT; NN nElist2; TK RparT]} ∧
  cmlG.rules⟨mkNT nEseq⟩ = {[NN nE; TK SemicolonT; NN nEseq]; [NN nE]} ∧
  cmlG.rules⟨mkNT nErel⟩ = {[NN nErel; NN nRelOps; NN nElistop]; [NN nElistop]} ∧
  cmlG.rules⟨mkNT nEmult⟩ = {[NN nEmult; NN nMultOps; NN nEapp]; [NN nEapp]} ∧
  cmlG.rules⟨mkNT nElogicOR⟩ = {[NN nElogicOR; TK OrelseT; NN nElogicAND]; [NN nElogicAND]} ∧
  cmlG.rules⟨mkNT nElogicAND⟩ = {[NN nElogicAND; TK AndalsoT; NN nEtyped]; [NN nEtyped]} ∧
  cmlG.rules⟨mkNT nEliteral⟩ =
  {[TK (IntT i)] | T} ∪ {[TK (CharT c)] | T} ∪ {[TK (StringT m)] | T} ∪ {[TK (WordT n)] | T} ∪ {[TK (FFIT m)] | T} ∧
  cmlG.rules⟨mkNT nElistop⟩ = {[NN nEadd; NN nListOps; NN nElistop]; [NN nEadd]} ∧
  cmlG.rules⟨mkNT nElist2⟩ = {[NN nE; TK CommaT; NN nElist1]} ∧
  cmlG.rules⟨mkNT nElist1⟩ = {[NN nE]; [NN nE; TK CommaT; NN nElist1]} ∧
  cmlG.rules⟨mkNT nEhandle⟩ = {[NN nElogicOR]; [NN nElogicOR; TK HandleT; NN nPEs]} ∧
  cmlG.rules⟨mkNT nEcomp⟩ = {[NN nEcomp; NN nCompOps; NN nErel]; [NN nErel]} ∧
  cmlG.rules⟨mkNT nEbefore⟩ = {[NN nEbefore; TK (AlphaT «before»); NN nEcomp]; [NN nEcomp]} ∧
  cmlG.rules⟨mkNT nEbase⟩ =
  {[TK LparT; NN nEseq; TK RparT]; [NN nEtuple]; [TK LparT; TK RparT]; [NN nFQV]; [NN nConstructorName]; [NN nEliteral];
   [TK LetT; NN nLetDecs; TK InT; NN nEseq; TK EndT]; [TK LbrackT; TK RbrackT]; [TK LbrackT; NN nElist1; TK RbrackT];
   [TK OpT; NN nOpID]} ∧ cmlG.rules⟨mkNT nEapp⟩ = {[NN nEapp; NN nEbase]; [NN nEbase]} ∧
  cmlG.rules⟨mkNT nEadd⟩ = {[NN nEadd; NN nAddOps; NN nEmult]; [NN nEmult]} ∧
  cmlG.rules⟨mkNT nE⟩ =
  {[TK IfT; NN nE; TK ThenT; NN nE; TK ElseT; NN nE]; [TK CaseT; NN nE; TK OfT; NN nPEs];
   [TK FnT; NN nPattern; TK DarrowT; NN nE]; [TK RaiseT; NN nE]; [NN nEhandle]} ∧
  cmlG.rules⟨mkNT nDtypeDecls⟩ = {[NN nDtypeDecl]; [NN nDtypeDecls; TK AndT; NN nDtypeDecl]} ∧
  cmlG.rules⟨mkNT nDtypeDecl⟩ = {[NN nTypeName; TK EqualsT; NN nDtypeCons]} ∧
  cmlG.rules⟨mkNT nDtypeCons⟩ = {[NN nDconstructor]; [NN nDtypeCons; TK BarT; NN nDconstructor]} ∧
  cmlG.rules⟨mkNT nDecls⟩ = {[NN nDecl; NN nDecls]; [TK SemicolonT; NN nDecls]; []} ∧
  cmlG.rules⟨mkNT nDecl⟩ =
  {[TK ValT; NN nPattern; TK EqualsT; NN nE]; [TK FunT; NN nAndFDecls]; [NN nTypeDec];
   [TK ExceptionT; NN nDconstructor]; [NN nTypeAbbrevDec]; [TK LocalT; NN nDecls; TK InT; NN nDecls; TK EndT];
   [NN nStructure]; [TK OpenT; NN nModPath]} ∧
  cmlG.rules⟨mkNT nDconstructor⟩ = {[NN nUQConstructorName; NN nTbaseList]} ∧
  cmlG.rules⟨mkNT nDType⟩ = {[NN nDType; NN nTyOp]; [NN nTbase]} ∧
  cmlG.rules⟨mkNT nConstructorName⟩ =
  [NN nUQConstructorName] INSERT {[TK (LongidT str s)] | (str,s) | s ≠ «» ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0)} ∧
  cmlG.rules⟨mkNT nCompOps⟩ = {[TK (AlphaT «o»)]; [TK (SymbolT «:=»)]} ∧
  cmlG.rules⟨mkNT nAndFDecls⟩ = {[NN nFDecl]; [NN nAndFDecls; TK AndT; NN nFDecl]} ∧
  cmlG.rules⟨mkNT nAddOps⟩ = {[TK (SymbolT s)] | validAddSym (explode s)} -/
theorem cmlG_applied :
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
  exact Aux.M3PartA.grammar_rules

/- HOL4: FDOM cmlG.rules =
  {mkNT nNonETopLevelDecs; mkNT nTopLevelDecs; mkNT nStructure; mkNT nDecls; mkNT nDecl;
   mkNT nOptionalSignatureAscription; mkNT nSignatureValue; mkNT nSpecLineList; mkNT nOptTypEqn; mkNT nSpecLine;
   mkNT nModPath; mkNT nStructName; mkNT nPEs; mkNT nPEsfx; mkNT nPE; mkNT nPbaseList1; mkNT nPatternList; mkNT nPtuple;
   mkNT nPattern; mkNT nPas; mkNT nPcons; mkNT nPapp; mkNT nPConApp; mkNT nPbase; mkNT nLetDecs; mkNT nLetDec;
   mkNT nAndFDecls; mkNT nFDecl; mkNT nE; mkNT nEhandle; mkNT nElogicOR; mkNT nElogicAND; mkNT nEtyped; mkNT nEbefore;
   mkNT nEcomp; mkNT nErel; mkNT nElistop; mkNT nEadd; mkNT nEmult; mkNT nListOps; mkNT nCompOps; mkNT nRelOps;
   mkNT nAddOps; mkNT nMultOps; mkNT nEapp; mkNT nElist1; mkNT nElist2; mkNT nEtuple; mkNT nEseq; mkNT nEbase;
   mkNT nEliteral; mkNT nOpID; mkNT nFQV; mkNT nV; mkNT nConstructorName; mkNT nUQConstructorName; mkNT nTypeAbbrevDec;
   mkNT nTypeDec; mkNT nDtypeDecls; mkNT nDtypeDecl; mkNT nDtypeCons; mkNT nDconstructor; mkNT nTyVarList;
   mkNT nTypeName; mkNT nPTbase; mkNT nTbaseList; mkNT nType; mkNT nPType; mkNT nDType; mkNT nTbase; mkNT nTypeList2;
   mkNT nTypeList1; mkNT nTyOp; mkNT nTyvarN; mkNT nUQTyOp} -/
theorem cmlG_FDOM :
    FDOM cmlG.rules =
      LIST_TO_SET
        [gram.mkNT gram.nNonETopLevelDecs, gram.mkNT gram.nTopLevelDecs, gram.mkNT gram.nStructure,
          gram.mkNT gram.nDecls, gram.mkNT gram.nDecl, gram.mkNT gram.nOptionalSignatureAscription,
          gram.mkNT gram.nSignatureValue, gram.mkNT gram.nSpecLineList, gram.mkNT gram.nOptTypEqn,
          gram.mkNT gram.nSpecLine, gram.mkNT gram.nModPath, gram.mkNT gram.nStructName, gram.mkNT gram.nPEs,
          gram.mkNT gram.nPEsfx, gram.mkNT gram.nPE, gram.mkNT gram.nPbaseList1, gram.mkNT gram.nPatternList,
          gram.mkNT gram.nPtuple, gram.mkNT gram.nPattern, gram.mkNT gram.nPas, gram.mkNT gram.nPcons,
          gram.mkNT gram.nPapp, gram.mkNT gram.nPConApp, gram.mkNT gram.nPbase, gram.mkNT gram.nLetDecs,
          gram.mkNT gram.nLetDec, gram.mkNT gram.nAndFDecls, gram.mkNT gram.nFDecl, gram.mkNT gram.nE,
          gram.mkNT gram.nEhandle, gram.mkNT gram.nElogicOR, gram.mkNT gram.nElogicAND, gram.mkNT gram.nEtyped,
          gram.mkNT gram.nEbefore, gram.mkNT gram.nEcomp, gram.mkNT gram.nErel, gram.mkNT gram.nElistop,
          gram.mkNT gram.nEadd, gram.mkNT gram.nEmult, gram.mkNT gram.nListOps, gram.mkNT gram.nCompOps,
          gram.mkNT gram.nRelOps, gram.mkNT gram.nAddOps, gram.mkNT gram.nMultOps, gram.mkNT gram.nEapp,
          gram.mkNT gram.nElist1, gram.mkNT gram.nElist2, gram.mkNT gram.nEtuple, gram.mkNT gram.nEseq,
          gram.mkNT gram.nEbase, gram.mkNT gram.nEliteral, gram.mkNT gram.nOpID, gram.mkNT gram.nFQV,
          gram.mkNT gram.nV, gram.mkNT gram.nConstructorName, gram.mkNT gram.nUQConstructorName,
          gram.mkNT gram.nTypeAbbrevDec, gram.mkNT gram.nTypeDec, gram.mkNT gram.nDtypeDecls,
          gram.mkNT gram.nDtypeDecl, gram.mkNT gram.nDtypeCons, gram.mkNT gram.nDconstructor,
          gram.mkNT gram.nTyVarList, gram.mkNT gram.nTypeName, gram.mkNT gram.nPTbase,
          gram.mkNT gram.nTbaseList, gram.mkNT gram.nType, gram.mkNT gram.nPType, gram.mkNT gram.nDType,
          gram.mkNT gram.nTbase, gram.mkNT gram.nTypeList2, gram.mkNT gram.nTypeList1, gram.mkNT gram.nTyOp,
          gram.mkNT gram.nTyvarN, gram.mkNT gram.nUQTyOp] := by
  exact Aux.M3PartA.empty_update_domain _

/- HOL4: (x,y) = z ⇔ x = FST z ∧ y = SND z -/
theorem paireq {α β : Type} (x : α) (y : β) (z : α × β) :
    (x, y) = z ↔ x = Prod.fst z ∧ y = Prod.snd z := by
  cases z
  simp

/- HOL4: GSPEC f ∩ Q =
    GSPEC (S ($, o FST o f) (S ($/\ o SND o f) (Q o FST o f))) -/
theorem GSPEC_INTER {α β : Type} (f : α → β × Prop) (Q : HOL.set β) :
    INTER (GSPEC f) Q = GSPEC (S (Prod.mk ∘ Prod.fst ∘ f) (S (And ∘ Prod.snd ∘ f) (Q ∘ Prod.fst ∘ f))) := by
  funext x
  apply propext
  have h (i : α) : (x, True) = f i ↔ x = (f i).1 ∧ (f i).2 := by
    rw [paireq]
    simp
  simp only [INTER, GSPEC, S, Function.comp_apply, Prod.mk.injEq, h]
  grind

/- HOL4: (a ∪ b) ∩ c = (a ∩ c) ∪ (b ∩ c) -/
theorem RIGHT_INTER_OVER_UNION {α : Type} (a b c : HOL.set α) :
    INTER (UNION a b) c = UNION (INTER a c) (INTER b c) := by
  funext x
  exact propext (by unfold INTER UNION; grind)

/- HOL4: GSPEC f x ⇔ x IN GSPEC f -/
theorem GSPEC_applied {α β : Type} (f : α → β × Prop) (x : β) :
    GSPEC f x ↔ x ∈ GSPEC f := by
  rfl

/- HOL4: nullableML G (N INSERT sn) (NT N :: rest) = F -/
theorem nullloop_th {α β : Type} (G : grammar.grammar α β) (N : grammar.inf β)
    (sn : HOL.set (grammar.inf β)) (rest : List (grammar.symbol α β)) :
    NTproperties.nullableML G (INSERT N sn) (grammar.symbol.NT N :: rest) = False := by
  unfold NTproperties.nullableML
  cases h : FCARD G.rules <;> cases hl : FLOOKUP G.rules N <;> simp [NTproperties.nullableML.go, hl, INSERT]

/- HOL4: nullableML G sn (x :: y :: z) <=>
      nullableML G sn [x] ∧ nullableML G sn [y] ∧
      nullableML G sn z -/
theorem null2 {α β : Type} (G : grammar.grammar α β) (sn : HOL.set (grammar.inf β))
    (x y : grammar.symbol α β) (z : List (grammar.symbol α β)) :
    NTproperties.nullableML G sn (x :: y :: z) ↔
      NTproperties.nullableML G sn [x] ∧ NTproperties.nullableML G sn [y] ∧ NTproperties.nullableML G sn z := by
  unfold NTproperties.nullableML
  have cons_iff (a : grammar.symbol α β) (l : List (grammar.symbol α β)) :
      NTproperties.nullableML.go G (FCARD G.rules) sn (a :: l) ↔
        NTproperties.nullableML.go G (FCARD G.rules) sn [a] ∧ NTproperties.nullableML.go G (FCARD G.rules) sn l := by
    cases a with
    | TOK => simp [NTproperties.nullableML.go]
    | NT n =>
      cases h : FCARD G.rules <;> cases hl : FLOOKUP G.rules n <;>
        simp [NTproperties.nullableML.go, hl, and_assoc]
  rw [cons_iff x (y :: z), cons_iff y z]

/- HOL4: ∀G i pt. ptree_fringe pt = MAP TOK i ∧ valid_ptree G pt ⇒
           LENGTH i ∈ fringe_lengths G [ptree_head pt] -/
theorem fringe_length_ptree {α β γ : Type} :
    ∀ (G : grammar.grammar α β) i (pt : parsetree α β γ),
      grammar.ptree_fringe pt = MAP grammar.symbol.TOK i ∧ grammar.valid_ptree G pt →
        LENGTH i ∈ fringe_lengths G [grammar.ptree_head pt] := by
  rintro G i pt ⟨hf,hv⟩
  exact ⟨i, by simpa only [← hf] using Aux.M3PartA.tree_derives G pt hv, rfl⟩

/- HOL4: ∀G s. ¬nullable G [s] ⇒
          ∀pt. ptree_head pt = s ⇒ valid_ptree G pt ⇒
               0 < LENGTH (ptree_fringe pt) -/
theorem fringe_length_not_nullable {α β γ : Type} :
    ∀ (G : grammar.grammar α β) s,
      ¬NTproperties.nullable G [s] →
        (∀ (pt : parsetree α β γ),
          grammar.ptree_head pt = s → grammar.valid_ptree G pt → 0 < LENGTH (grammar.ptree_fringe pt)) := by
  intro G s hn pt hh hv
  apply Classical.byContradiction
  intro he
  have hf : grammar.ptree_fringe pt = [] := List.length_eq_zero_iff.mp (by change ¬ 0 < (grammar.ptree_fringe pt).length at he; omega)
  obtain ⟨l, hd, hl⟩ := fringe_length_ptree G [] pt ⟨hf, hv⟩
  have hl' : l = [] := List.length_eq_zero_iff.mp hl.symm
  subst l
  rw [hh] at hd
  exact hn hd

/- HOL4: derives G [TOK t] l ⇔ (l = [TOK t]) -/
theorem derives_singleTOK {α β : Type} (G : grammar.grammar α β) (t : α) (l : List (grammar.symbol α β)) :
    grammar.derives G [grammar.symbol.TOK t] l ↔ l = [grammar.symbol.TOK t] := by
  constructor
  · intro h
    cases h with
    | refl => rfl
    | step _ _ _ hd _ =>
      obtain ⟨p, n, r, s, hp, _⟩ := hd
      cases p with
      | nil => simp at hp
      | cons a p =>
        have he := congrArg List.length hp
        simp at he
  · rintro rfl
    exact .refl _

/- HOL4: fringe_lengths cmlG [NT (mkNT nV)] = {1} -/
theorem fringe_lengths_V :
    fringe_lengths gram.cmlG [gram.NN gram.nV] = LIST_TO_SET [1] := by
  funext n
  apply propext
  constructor
  · rintro ⟨i, hd, rfl⟩
    generalize hx : [NN nV] = src at hd
    cases hd with
    | refl =>
      cases i <;> simp [NN] at hx
    | step src mid dst step tail =>
      obtain ⟨p, sym, rhs, q, hsrc, rfl, _, hr⟩ := step
      rw [← hx] at hsrc
      have len := congrArg List.length hsrc
      have hp : p = [] := List.length_eq_zero_iff.mp (by simp at len; omega)
      have hq : q = [] := List.length_eq_zero_iff.mp (by simp at len; omega)
      subst p; subst q
      simp [NN] at hsrc
      subst sym
      change FAPPLY cmlG.rules (mkNT nV) rhs at hr
      rw [cmlG_applied.1] at hr
      rcases hr with ⟨s, rfl, _⟩ | ⟨s, rfl, _⟩
      all_goals
        simp only [List.nil_append, List.append_nil] at tail
        have eq := (derives_singleTOK _ _ _).mp tail
        have hl := congrArg List.length eq
        simpa [LIST_TO_SET] using hl
  · intro hn
    have he : n = 1 := List.mem_singleton.mp hn
    subst n
    let tok := tokens.SymbolT (mlstring.mlit "~")
    refine ⟨[tok], RTC.step _ [TK tok] _ ?_ (.refl _), rfl⟩
    refine ⟨[],mkNT nV,[TK tok],[],rfl,rfl,?_,?_⟩
    · change FDOM cmlG.rules _
      rw [cmlG_FDOM]
      change _ ∈ (_ : List gram.NT)
      repeat' first | exact List.Mem.head _ | apply List.Mem.tail
    · change FAPPLY cmlG.rules _ _
      rw [cmlG_applied.1]
      exact Or.inr ⟨mlstring.mlit "~",rfl,Or.inl rfl⟩

/- HOL4: ∀P. (∀x. (∀y. LENGTH (real_fringe y) < LENGTH (real_fringe x) ∨
                real_fringe y = real_fringe x ∧
                (case ptree_head y of TK v => 0 | NT n => NT_rank n) <
                (case ptree_head x of TK v => 0 | NT n => NT_rank n) ⇒
                P y) ⇒
           P x) ⇒
      ∀x. P x -/
theorem parsing_ind :
    ∀ (P : mlptree → Prop),
      (∀ x,
          (∀ y,
              LENGTH (grammar.real_fringe y) < LENGTH (grammar.real_fringe x) ∨
                  grammar.real_fringe y = grammar.real_fringe x ∧
                    (match grammar.ptree_head y with
                      | grammar.symbol.TOK v => 0
                      | grammar.symbol.NT n => NT_rank n) <
                      (match grammar.ptree_head x with
                      | grammar.symbol.TOK v => 0
                      | grammar.symbol.NT n => NT_rank n) →
                P y) →
            P x) →
        (∀ x, P x) := by
  intro P step x
  let rank (t : mlptree) := match grammar.ptree_head t with
    | .TOK _ => 0
    | .NT n => NT_rank n
  let m (t : mlptree) := ((grammar.real_fringe t).length, rank t)
  exact (InvImage.wf m ((inferInstance : WellFoundedRelation (Nat × Nat)).wf)).induction x
    (fun t ih => step t fun y hy => ih y (by
      rcases hy with hl | ⟨he, hr⟩
      · exact Prod.Lex.left _ _ hl
      · change Prod.Lex (· < ·) (· < ·) ((grammar.real_fringe y).length, rank y) ((grammar.real_fringe t).length, rank t)
        rw [he]
        exact Prod.Lex.right _ hr))

end gramProps
