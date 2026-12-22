import CakeML.Aux.M3PartB.PegEvaluation

noncomputable section
namespace Aux.M3PartB
open HOL grammar gram tokens location mlstring cmlPEG

-- Evaluate a finite table with the decidable equality of its keys.
def tableLookup {α β : Type} [DecidableEq α] (k : α) (initial : Option β) (rows : List (α × β)) :=
  rows.foldl (fun acc row => if k = row.1 then some row.2 else acc) initial

theorem tableLookup_eq {α β : Type} [DecidableEq α] (k : α) (m : fmap α β) (xs : List (α × β)) :
    FLOOKUP (FUPDATE_LIST m xs) k = tableLookup k (FLOOKUP m k) xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    change FLOOKUP (FUPDATE_LIST (FUPDATE m r) rs) k = _
    rw [ih]
    unfold tableLookup
    simp only [List.foldl_cons]
    by_cases h : k = r.1 <;> simp [FLOOKUP,FUPDATE,h]

local notation "⦃" x "⦄" => HOL.INSERT x HOL.EMPTY
local infixl:65 " ∪ " => HOL.UNION

def productions : MMLnonT → set (List (symbol token MMLnonT))
  | .nNonETopLevelDecs => ⦃[NN nDecl, NN nNonETopLevelDecs]⦄ ∪ ⦃[TK SemicolonT, NN nTopLevelDecs]⦄ ∪ ⦃[]⦄
  | .nTopLevelDecs => ⦃[NN nE, TK SemicolonT, NN nTopLevelDecs]⦄ ∪ ⦃[NN nDecl, NN nNonETopLevelDecs]⦄ ∪
      ⦃[TK SemicolonT, NN nTopLevelDecs]⦄ ∪ ⦃[]⦄
  | .nStructure => ⦃[TK StructureT, NN nStructName, NN nOptionalSignatureAscription, TK EqualsT, TK StructT, NN nDecls, TK EndT]⦄
  | .nDecls => ⦃[NN nDecl, NN nDecls]⦄ ∪ ⦃[TK SemicolonT, NN nDecls]⦄ ∪ ⦃[]⦄
  | .nDecl => ⦃[TK ValT, NN nPattern, TK EqualsT, NN nE]⦄ ∪ ⦃[TK FunT, NN nAndFDecls]⦄ ∪ ⦃[NN nTypeDec]⦄ ∪
      ⦃[TK ExceptionT, NN nDconstructor]⦄ ∪ ⦃[NN nTypeAbbrevDec]⦄ ∪
      ⦃[TK LocalT, NN nDecls, TK InT, NN nDecls, TK EndT]⦄ ∪ ⦃[NN nStructure]⦄ ∪ ⦃[TK OpenT, NN nModPath]⦄
  | .nOptionalSignatureAscription => ⦃[TK SealT, NN nSignatureValue]⦄ ∪ ⦃[]⦄
  | .nSignatureValue => ⦃[TK SigT, NN nSpecLineList, TK EndT]⦄
  | .nSpecLineList => ⦃[NN nSpecLine, NN nSpecLineList]⦄ ∪ ⦃[TK SemicolonT, NN nSpecLineList]⦄ ∪ ⦃[]⦄
  | .nOptTypEqn => ⦃[TK EqualsT, NN nType]⦄ ∪ ⦃[]⦄
  | .nSpecLine => ⦃[TK ValT, NN nV, TK ColonT, NN nType]⦄ ∪ ⦃[TK TypeT, NN nTypeName, NN nOptTypEqn]⦄ ∪
      ⦃[TK ExceptionT, NN nDconstructor]⦄ ∪ ⦃[NN nTypeDec]⦄
  | .nModPath => ⦃[NN nStructName]⦄ ∪
      (fun r => ∃ path s, r = [TK (LongidT path s)] ∧ (validModPath path ∧ validModName s))
  | .nStructName => (fun r => ∃ s, r = [TK (AlphaT s)] ∧ s ≠ mlit "")
  | .nPEs => ⦃[NN nPattern, TK DarrowT, NN nPE]⦄
  | .nPEsfx => ⦃[]⦄ ∪ ⦃[TK HandleT, NN nPEs]⦄ ∪ ⦃[TK BarT, NN nPEs]⦄
  | .nPE => ⦃[TK CaseT, NN nE, TK OfT, NN nPEs]⦄ ∪ ⦃[TK IfT, NN nE, TK ThenT, NN nE, TK ElseT, NN nPE]⦄ ∪
      ⦃[TK FnT, NN nPattern, TK DarrowT, NN nE]⦄ ∪ ⦃[TK RaiseT, NN nPE]⦄ ∪ ⦃[NN nElogicOR, NN nPEsfx]⦄
  | .nPbaseList1 => ⦃[NN nPbase]⦄ ∪ ⦃[NN nPbase, NN nPbaseList1]⦄
  | .nPatternList => ⦃[NN nPattern]⦄ ∪ ⦃[NN nPattern, TK CommaT, NN nPatternList]⦄
  | .nPtuple => ⦃[TK LparT, TK RparT]⦄ ∪ ⦃[TK LparT, NN nPatternList, TK RparT]⦄
  | .nPattern => ⦃[NN nPas]⦄ ∪ ⦃[NN nPas, TK ColonT, NN nType]⦄
  | .nPas => ⦃[NN nV, TK AsT, NN nPcons]⦄ ∪ ⦃[NN nPcons]⦄
  | .nPcons => ⦃[NN nPapp, TK (SymbolT (mlit "::")), NN nPcons]⦄ ∪ ⦃[NN nPapp]⦄
  | .nPapp => ⦃[NN nPConApp, NN nPbase]⦄ ∪ ⦃[NN nPbase]⦄
  | .nPConApp => ⦃[NN nConstructorName]⦄ ∪ ⦃[NN nPConApp, NN nPbase]⦄
  | .nPbase => ⦃[NN nV]⦄ ∪ ⦃[NN nConstructorName]⦄ ∪ (fun r => ∃ i, r = [TK (IntT i)] ∧ True) ∪
      (fun r => ∃ m, r = [TK (StringT m)] ∧ True) ∪ (fun r => ∃ c, r = [TK (CharT c)] ∧ True) ∪
      ⦃[NN nPtuple]⦄ ∪ ⦃[TK UnderbarT]⦄ ∪ ⦃[TK LbrackT, TK RbrackT]⦄ ∪ ⦃[TK LbrackT, NN nPatternList, TK RbrackT]⦄ ∪
      ⦃[TK OpT, NN nOpID]⦄
  | .nLetDecs => ⦃[NN nLetDec, NN nLetDecs]⦄ ∪ ⦃[TK SemicolonT, NN nLetDecs]⦄ ∪ ⦃[]⦄
  | .nLetDec => ⦃[TK ValT, NN nPattern, TK EqualsT, NN nE]⦄ ∪ ⦃[TK FunT, NN nAndFDecls]⦄ ∪ ⦃[TK OpenT, NN nModPath]⦄
  | .nAndFDecls => ⦃[NN nFDecl]⦄ ∪ ⦃[NN nAndFDecls, TK AndT, NN nFDecl]⦄
  | .nFDecl => ⦃[NN nV, NN nPbaseList1, TK EqualsT, NN nE]⦄ ∪
      ⦃[NN nV, NN nPbaseList1, TK ColonT, NN nType, TK EqualsT, NN nE]⦄
  | .nE => ⦃[TK IfT, NN nE, TK ThenT, NN nE, TK ElseT, NN nE]⦄ ∪ ⦃[TK CaseT, NN nE, TK OfT, NN nPEs]⦄ ∪
      ⦃[TK FnT, NN nPattern, TK DarrowT, NN nE]⦄ ∪ ⦃[TK RaiseT, NN nE]⦄ ∪ ⦃[NN nEhandle]⦄
  | .nEhandle => ⦃[NN nElogicOR]⦄ ∪ ⦃[NN nElogicOR, TK HandleT, NN nPEs]⦄
  | .nElogicOR => ⦃[NN nElogicOR, TK OrelseT, NN nElogicAND]⦄ ∪ ⦃[NN nElogicAND]⦄
  | .nElogicAND => ⦃[NN nElogicAND, TK AndalsoT, NN nEtyped]⦄ ∪ ⦃[NN nEtyped]⦄
  | .nEtyped => ⦃[NN nEbefore]⦄ ∪ ⦃[NN nEbefore, TK ColonT, NN nType]⦄
  | .nEbefore => ⦃[NN nEbefore, TK (AlphaT (mlit "before")), NN nEcomp]⦄ ∪ ⦃[NN nEcomp]⦄
  | .nEcomp => ⦃[NN nEcomp, NN nCompOps, NN nErel]⦄ ∪ ⦃[NN nErel]⦄
  | .nErel => ⦃[NN nErel, NN nRelOps, NN nElistop]⦄ ∪ ⦃[NN nElistop]⦄
  | .nElistop => ⦃[NN nEadd, NN nListOps, NN nElistop]⦄ ∪ ⦃[NN nEadd]⦄
  | .nEadd => ⦃[NN nEadd, NN nAddOps, NN nEmult]⦄ ∪ ⦃[NN nEmult]⦄
  | .nEmult => ⦃[NN nEmult, NN nMultOps, NN nEapp]⦄ ∪ ⦃[NN nEapp]⦄
  | .nListOps => (fun r => ∃ s, r = [TK (SymbolT s)] ∧ validListSym (explode s))
  | .nCompOps => ⦃[TK (AlphaT (mlit "o"))]⦄ ∪ ⦃[TK (SymbolT (mlit ":="))]⦄
  | .nRelOps => (fun r => ∃ s, r = [TK (SymbolT s)] ∧ validRelSym (explode s)) ∪ ⦃[TK EqualsT]⦄
  | .nAddOps => (fun r => ∃ s, r = [TK (SymbolT s)] ∧ validAddSym (explode s))
  | .nMultOps => INSERT [TK (AlphaT (mlit "div"))] (INSERT [TK (AlphaT (mlit "mod"))] (INSERT [TK StarT] EMPTY)) ∪
      (fun r => ∃ s, r = [TK (SymbolT s)] ∧ validMultSym (explode s))
  | .nEapp => ⦃[NN nEapp, NN nEbase]⦄ ∪ ⦃[NN nEbase]⦄
  | .nElist1 => ⦃[NN nE]⦄ ∪ ⦃[NN nE, TK CommaT, NN nElist1]⦄
  | .nElist2 => ⦃[NN nE, TK CommaT, NN nElist1]⦄
  | .nEtuple => ⦃[TK LparT, NN nElist2, TK RparT]⦄
  | .nEseq => ⦃[NN nE, TK SemicolonT, NN nEseq]⦄ ∪ ⦃[NN nE]⦄
  | .nEbase => ⦃[TK LparT, NN nEseq, TK RparT]⦄ ∪ ⦃[NN nEtuple]⦄ ∪ ⦃[TK LparT, TK RparT]⦄ ∪ ⦃[NN nFQV]⦄ ∪
      ⦃[NN nConstructorName]⦄ ∪ ⦃[NN nEliteral]⦄ ∪ ⦃[TK LetT, NN nLetDecs, TK InT, NN nEseq, TK EndT]⦄ ∪
      ⦃[TK LbrackT, TK RbrackT]⦄ ∪ ⦃[TK LbrackT, NN nElist1, TK RbrackT]⦄ ∪ ⦃[TK OpT, NN nOpID]⦄
  | .nEliteral => (fun r => ∃ i, r = [TK (IntT i)] ∧ True) ∪ (fun r => ∃ c, r = [TK (CharT c)] ∧ True) ∪
      (fun r => ∃ m, r = [TK (StringT m)] ∧ True) ∪ (fun r => ∃ n, r = [TK (WordT n)] ∧ True) ∪
      (fun r => ∃ m, r = [TK (FFIT m)] ∧ True)
  | .nOpID => (fun r => ∃ str s, r = [TK (LongidT str s)] ∧ s ≠ mlit "") ∪
      (fun r => ∃ s, r = [TK (AlphaT s)] ∧ s ≠ mlit "") ∪
      (fun r => ∃ s, r = [TK (SymbolT s)] ∧ s ≠ mlit "") ∪
      ⦃[TK StarT]⦄ ∪ ⦃[TK EqualsT]⦄
  | .nFQV => ⦃[NN nV]⦄ ∪
      (fun r => ∃ str s, r = [TK (LongidT str s)] ∧
        (s ≠ mlit "" ∧ (isAlpha (strsub s 0) → ¬ isUpper (strsub s 0))))
  | .nV => (fun r => ∃ s, r = [TK (AlphaT s)] ∧
        (¬ IN s (INSERT (mlit "before") (INSERT (mlit "div") (INSERT (mlit "mod") (INSERT (mlit "o") EMPTY)))) ∧
         s ≠ mlit "" ∧ ¬ isUpper (strsub s 0))) ∪
      (fun r => ∃ s, r = [TK (SymbolT s)] ∧ validPrefixSym (explode s))
  | .nConstructorName => ⦃[NN nUQConstructorName]⦄ ∪
      (fun r => ∃ str s, r = [TK (LongidT str s)] ∧
        (s ≠ mlit "" ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0)))
  | .nUQConstructorName => (fun r => ∃ s, r = [TK (AlphaT s)] ∧ (s ≠ mlit "" ∧ isUpper (strsub s 0)))
  | .nTypeAbbrevDec => ⦃[TK TypeT, NN nTypeName, TK EqualsT, NN nType]⦄
  | .nTypeDec => ⦃[TK DatatypeT, NN nDtypeDecls]⦄
  | .nDtypeDecls => ⦃[NN nDtypeDecl]⦄ ∪ ⦃[NN nDtypeDecls, TK AndT, NN nDtypeDecl]⦄
  | .nDtypeDecl => ⦃[NN nTypeName, TK EqualsT, NN nDtypeCons]⦄
  | .nDtypeCons => ⦃[NN nDconstructor]⦄ ∪ ⦃[NN nDtypeCons, TK BarT, NN nDconstructor]⦄
  | .nDconstructor => ⦃[NN nUQConstructorName, NN nTbaseList]⦄
  | .nTyVarList => ⦃[NN nTyvarN]⦄ ∪ ⦃[NN nTyVarList, TK CommaT, NN nTyvarN]⦄
  | .nTypeName => ⦃[NN nUQTyOp]⦄ ∪ ⦃[TK LparT, NN nTyVarList, TK RparT, NN nUQTyOp]⦄ ∪
      (fun r => ∃ m, r = [TK (TyvarT m), NN nUQTyOp] ∧ True)
  | .nPTbase => (fun r => ∃ m, r = [TK (TyvarT m)] ∧ True) ∪ ⦃[NN nTyOp]⦄ ∪ ⦃[TK LparT, NN nType, TK RparT]⦄
  | .nTbaseList => ⦃[]⦄ ∪ ⦃[NN nPTbase, NN nTbaseList]⦄
  | .nType => ⦃[NN nPType]⦄ ∪ ⦃[NN nPType, TK ArrowT, NN nType]⦄
  | .nPType => ⦃[NN nDType, TK StarT, NN nPType]⦄ ∪ ⦃[NN nDType]⦄
  | .nDType => ⦃[NN nDType, NN nTyOp]⦄ ∪ ⦃[NN nTbase]⦄
  | .nTbase => (fun r => ∃ m, r = [TK (TyvarT m)] ∧ True) ∪ ⦃[NN nTyOp]⦄ ∪
      ⦃[TK LparT, NN nTypeList2, TK RparT, NN nTyOp]⦄ ∪ ⦃[TK LparT, NN nType, TK RparT]⦄
  | .nTypeList2 => ⦃[NN nType, TK CommaT, NN nTypeList1]⦄
  | .nTypeList1 => ⦃[NN nType]⦄ ∪ ⦃[NN nType, TK CommaT, NN nTypeList1]⦄
  | .nTyOp => ⦃[NN nUQTyOp]⦄ ∪ (fun r => ∃ p m, r = [TK (LongidT p m)] ∧ True)
  | .nTyvarN => (fun r => ∃ m, r = [TK (TyvarT m)] ∧ True)
  | .nUQTyOp => (fun r => ∃ m, r = [TK (AlphaT m)] ∧ True) ∪ (fun r => ∃ m, r = [TK (SymbolT m)] ∧ True)

set_option maxRecDepth 8192 in
theorem grammarLookup (n : MMLnonT) : FLOOKUP cmlG.rules (mkNT n) = some (productions n) := by
  unfold cmlG
  rw [tableLookup_eq]
  cases n <;> rfl

theorem nodeValid (n) (cs : Forest) :
    valid_lptree cmlG (mkNd (mkNT n) cs) ↔
      productions n (cs.map ptree_head) ∧ ∀ t ∈ cs, valid_lptree cmlG t := by
  have h : cmlG.rules.look (mkNT n) = some (productions n) := grammarLookup n
  simp [mkNd, valid_lptree, valid_locs, valid_ptree, ptree_list_loc, FDOM, FAPPLY, IN, MAP, h]
  grind

theorem leafValid (t : token) (l : locs) : valid_lptree cmlG (Lf (TK t,l)) := by
  simp [valid_lptree,valid_locs,valid_ptree]

theorem nodeHead (n) (cs : Forest) : ptree_head (mkNd n cs) = grammar.NT n := rfl
theorem leafHead (t : token) (l : locs) : ptree_head (Lf (TK t,l)) = TK t := rfl

theorem nodeFringe (n) (cs : Forest) :
    real_fringe (mkNd n cs) = (cs.map real_fringe).flatten := by
  simp [mkNd,real_fringe,Aux.FLAT_eq,MAP]

theorem leafFringe (t : token) (l : locs) : real_fringe (Lf (TK t,l) : mlptree) = [(TK t,l)] := by
  simp [real_fringe]

end Aux.M3PartB
