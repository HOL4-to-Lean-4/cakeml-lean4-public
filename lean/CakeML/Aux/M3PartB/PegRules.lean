import CakeML.Aux.M3PartB.PegFolds

noncomputable section
namespace Aux.M3PartB
open HOL grammar gram tokens location mlstring cmlPEG peg tokenUtils
set_option linter.unusedSimpArgs false

local macro "readRule" : tactic => `(tactic|
  dsimp only [entryOK, parserRows, tableRows, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some])

-- Expand the combinators, then check the constructor and its children against the grammar.
local macro "verifyRule" : tactic => `(tactic| (
  readRule
  simp only [checksSeries, List.foldr_cons, List.foldr_nil, checksSeq, checksMap, checksChoices,
    checksNoChoice, cmlPEG.«try», checksEqTok, checksNamed, checksEmpty, checksToken, peg_V,
    peg_longV, peg_UQConstructorName, peg_StructName, peg_EbaseParen, tokSymP, MAP, List.map_cons,
    List.map_nil, I, Function.comp_apply, List.cons_append, List.nil_append, List.append_nil,
    and_true, bindNT, bindNT0, mktokLf, peg_EbaseParenFn, destLf, tokenUtils.destTOK,
    Option.bind_some, reduceCtorEq, ↓reduceIte]
  repeat' first | apply And.intro | intro
  all_goals try simp only [isIntCases, isStringCases, isWordTCases, isCharTCases, isTyvarTCases,
    isAlphaSymCases, isLongidCases, isFFICases, isModCases, destLongidPair, destSymbolT_EQ_SOME,
    destAlphaT_EQ_SOME] at *
  all_goals simp_all [TreeResult, nodeValid, productions, INSERT, UNION, EMPTY, IN, nodeHead,
    leafHead, nodeFringe, leafFringe, leafValid, List.append_assoc]
  all_goals grind
))

theorem checkV : entryOK 0 := by verifyRule
theorem checkTyvarN : entryOK 1 := by verifyRule
theorem checkFQV : entryOK 2 := by verifyRule
theorem checkElist1 : entryOK 4 := by verifyRule
theorem checkMultOps : entryOK 5 := by verifyRule
theorem checkAddOps : entryOK 6 := by verifyRule
theorem checkRelOps : entryOK 7 := by verifyRule
theorem checkListOps : entryOK 8 := by verifyRule
theorem checkCompOps : entryOK 9 := by verifyRule
theorem checkOpID : entryOK 10 := by verifyRule
theorem checkEliteral : entryOK 11 := by verifyRule
theorem checkEbase : entryOK 12 := by verifyRule
theorem checkEseq : entryOK 13 := by verifyRule
theorem checkElistop : entryOK 16 := by verifyRule
theorem checkEtyped : entryOK 20 := by verifyRule
theorem checkEhandle : entryOK 23 := by verifyRule
theorem checkE : entryOK 24 := by verifyRule
theorem checkPEs : entryOK 25 := by verifyRule
theorem checkPE : entryOK 26 := by verifyRule
theorem checkPEsfx : entryOK 27 := by verifyRule
theorem checkFDecl : entryOK 29 := by verifyRule
theorem checkPbaseList1 : entryOK 30 := by verifyRule
theorem checkType : entryOK 31 := by verifyRule
theorem checkTbase : entryOK 33 := by verifyRule
theorem checkPTbase : entryOK 34 := by verifyRule
theorem checkTypeList2 : entryOK 35 := by verifyRule
theorem checkTypeList1 : entryOK 36 := by verifyRule
theorem checkTbaseList : entryOK 37 := by verifyRule
theorem checkTyOp : entryOK 38 := by verifyRule
theorem checkUQTyOp : entryOK 39 := by verifyRule
theorem checkPType : entryOK 40 := by verifyRule
theorem checkTypeName : entryOK 41 := by verifyRule
theorem checkDconstructor : entryOK 45 := by verifyRule
theorem checkUQConstructorName : entryOK 46 := by verifyRule
theorem checkConstructorName : entryOK 47 := by verifyRule
theorem checkPbase : entryOK 48 := by verifyRule
theorem checkPcons : entryOK 50 := by verifyRule
theorem checkPas : entryOK 51 := by verifyRule
theorem checkPattern : entryOK 52 := by verifyRule
theorem checkPatternList : entryOK 53 := by verifyRule
theorem checkPtuple : entryOK 54 := by verifyRule
theorem checkLetDec : entryOK 55 := by verifyRule
theorem checkLetDecs : entryOK 56 := by verifyRule
theorem checkDecl : entryOK 57 := by verifyRule
theorem checkTypeAbbrevDec : entryOK 58 := by verifyRule
theorem checkDecls : entryOK 59 := by verifyRule
theorem checkOptTypEqn : entryOK 60 := by verifyRule
theorem checkSpecLine : entryOK 61 := by verifyRule
theorem checkSpecLineList : entryOK 62 := by verifyRule
theorem checkSignatureValue : entryOK 63 := by verifyRule
theorem checkOptionalSignatureAscription : entryOK 64 := by verifyRule
theorem checkStructName : entryOK 65 := by verifyRule
theorem checkModPath : entryOK 66 := by verifyRule
theorem checkStructure : entryOK 67 := by verifyRule
theorem checkTopLevelDecs : entryOK 68 := by verifyRule
theorem checkNonETopLevelDecs : entryOK 69 := by verifyRule

local macro "verifyInfix" : tactic => `(tactic| (
  apply infixChecks (namedSymbol _) (by first | exact namedSymbol _ | exact tokenSymbol _) <;>
    simp [productions, INSERT, UNION, EMPTY]
))

theorem checkEapp : entryOK 3 := by
  readRule
  apply applicationRule <;> simp [productions,INSERT,UNION,EMPTY]

theorem checkEmult : entryOK 14 := by
  readRule
  verifyInfix

theorem checkEadd : entryOK 15 := by
  readRule
  verifyInfix

theorem checkErel : entryOK 17 := by
  readRule
  verifyInfix

theorem checkEcomp : entryOK 18 := by
  readRule
  verifyInfix

theorem checkEbefore : entryOK 19 := by
  readRule
  verifyInfix

theorem checkElogicAND : entryOK 21 := by
  readRule
  verifyInfix

theorem checkElogicOR : entryOK 22 := by
  readRule
  verifyInfix

theorem checkAndFDecls : entryOK 28 := by
  readRule
  verifyInfix

theorem checkDType : entryOK 32 := by
  readRule
  apply applicationRule <;> simp [productions,INSERT,UNION,EMPTY]

theorem checkTyVarList : entryOK 42 := by
  readRule
  verifyInfix

theorem checkTypeDec : entryOK 43 := by
  readRule
  simp only [peg_TypeDec,checksSeries,List.foldr_cons,List.foldr_nil,checksSeq,checksNamed,checksEqTok,
    checksEmpty,List.cons_append,List.nil_append,List.append_nil]
  intros
  refine checksUsingTree (n := nDtypeDecls) ?_ ?_
  · verifyInfix
  intros
  simp_all [TreeResult,bindNT,bindNT0,nodeValid,productions,INSERT,UNION,EMPTY,nodeHead,leafHead,
    nodeFringe,leafFringe,leafValid,List.append_assoc]

theorem checkDtypeDecl : entryOK 44 := by
  readRule
  simp only [peg_TypeDec,checksSeries,List.foldr_cons,List.foldr_nil,checksSeq,checksNamed,checksEqTok,
    checksEmpty,List.cons_append,List.nil_append,List.append_nil]
  intros
  refine checksUsingTree (n := nDtypeCons) ?_ ?_
  · verifyInfix
  intros
  simp_all [TreeResult,bindNT,bindNT0,nodeValid,productions,INSERT,UNION,EMPTY,nodeHead,leafHead,
    nodeFringe,leafFringe,leafValid,List.append_assoc]

theorem checkPapp : entryOK 49 := by
  readRule
  rw [checksChoices]
  constructor
  · exact constructorApplication
  · simp only [checksChoices,checksNoChoice,and_true,checksMap,checksNamed]
    intro t hd v
    simp [TreeResult, bindNT, bindNT0, nodeValid, productions, INSERT, UNION, EMPTY, hd, v, nodeHead, nodeFringe]

theorem checkedEntry : ∀ i, i < parserRows.length → entryOK i
  | 0, _ => checkV
  | 1, _ => checkTyvarN
  | 2, _ => checkFQV
  | 3, _ => checkEapp
  | 4, _ => checkElist1
  | 5, _ => checkMultOps
  | 6, _ => checkAddOps
  | 7, _ => checkRelOps
  | 8, _ => checkListOps
  | 9, _ => checkCompOps
  | 10, _ => checkOpID
  | 11, _ => checkEliteral
  | 12, _ => checkEbase
  | 13, _ => checkEseq
  | 14, _ => checkEmult
  | 15, _ => checkEadd
  | 16, _ => checkElistop
  | 17, _ => checkErel
  | 18, _ => checkEcomp
  | 19, _ => checkEbefore
  | 20, _ => checkEtyped
  | 21, _ => checkElogicAND
  | 22, _ => checkElogicOR
  | 23, _ => checkEhandle
  | 24, _ => checkE
  | 25, _ => checkPEs
  | 26, _ => checkPE
  | 27, _ => checkPEsfx
  | 28, _ => checkAndFDecls
  | 29, _ => checkFDecl
  | 30, _ => checkPbaseList1
  | 31, _ => checkType
  | 32, _ => checkDType
  | 33, _ => checkTbase
  | 34, _ => checkPTbase
  | 35, _ => checkTypeList2
  | 36, _ => checkTypeList1
  | 37, _ => checkTbaseList
  | 38, _ => checkTyOp
  | 39, _ => checkUQTyOp
  | 40, _ => checkPType
  | 41, _ => checkTypeName
  | 42, _ => checkTyVarList
  | 43, _ => checkTypeDec
  | 44, _ => checkDtypeDecl
  | 45, _ => checkDconstructor
  | 46, _ => checkUQConstructorName
  | 47, _ => checkConstructorName
  | 48, _ => checkPbase
  | 49, _ => checkPapp
  | 50, _ => checkPcons
  | 51, _ => checkPas
  | 52, _ => checkPattern
  | 53, _ => checkPatternList
  | 54, _ => checkPtuple
  | 55, _ => checkLetDec
  | 56, _ => checkLetDecs
  | 57, _ => checkDecl
  | 58, _ => checkTypeAbbrevDec
  | 59, _ => checkDecls
  | 60, _ => checkOptTypEqn
  | 61, _ => checkSpecLine
  | 62, _ => checkSpecLineList
  | 63, _ => checkSignatureValue
  | 64, _ => checkOptionalSignatureAscription
  | 65, _ => checkStructName
  | 66, _ => checkModPath
  | 67, _ => checkStructure
  | 68, _ => checkTopLevelDecs
  | 69, _ => checkNonETopLevelDecs
  | k + 70, h => by change k + 70 < 70 at h; omega

theorem checkedRows (rows : List (gram.NT × Parser)) (m : fmap gram.NT Parser)
    (hm : ∀ n e, FLOOKUP m n = some e → Checks e (TreeResult n))
    (hs : ∀ row ∈ rows, Checks row.2 (TreeResult row.1)) :
    ∀ n e, FLOOKUP (FUPDATE_LIST m rows) n = some e → Checks e (TreeResult n) := by
  induction rows generalizing m with
  | nil => exact hm
  | cons r rs ih =>
    apply ih (FUPDATE m r) _ (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    intro n e h
    by_cases hn : n = r.1
    · simp [FLOOKUP,FUPDATE,hn] at h
      exact hn ▸ h ▸ hs r (by simp)
    · exact hm n e (by simpa [FLOOKUP,FUPDATE,hn] using h)

theorem parserRulesChecked (n e) (h : FLOOKUP cmlPEG.rules n = some e) : Checks e (TreeResult n) := by
  apply checkedRows parserRows FEMPTY _ _ n e h
  · intro _ _ hh
    contradiction
  · intro row hr
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
    simpa only [entryOK, List.getElem?_eq_getElem hi, Option.getD_some] using checkedEntry i hi

end Aux.M3PartB
