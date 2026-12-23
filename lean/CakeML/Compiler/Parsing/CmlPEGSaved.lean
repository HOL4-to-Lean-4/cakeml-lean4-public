import CakeML.Compiler.Parsing.CmlPEG
import CakeML.Aux.MCUPartD.PegNullable

namespace cmlPEG
open HOL gram peg

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nV) I) -/
theorem peg0_nV : ¬ peg0 cmlPEG (nt (mkNT nV) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nUQTyOp) I) -/
theorem peg0_nUQTyOp : ¬ peg0 cmlPEG (nt (mkNT nUQTyOp) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nUQConstructorName) I) -/
theorem peg0_nUQConstructorName : ¬ peg0 cmlPEG (nt (mkNT nUQConstructorName) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nTyvarN) I) -/
theorem peg0_nTyvarN : ¬ peg0 cmlPEG (nt (mkNT nTyvarN) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nTypeName) I) -/
theorem peg0_nTypeName : ¬ peg0 cmlPEG (nt (mkNT nTypeName) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nTypeList2) I) -/
theorem peg0_nTypeList2 : ¬ peg0 cmlPEG (nt (mkNT nTypeList2) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nTypeList1) I) -/
theorem peg0_nTypeList1 : ¬ peg0 cmlPEG (nt (mkNT nTypeList1) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nTypeDec) I) -/
theorem peg0_nTypeDec : ¬ peg0 cmlPEG (nt (mkNT nTypeDec) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nTypeAbbrevDec) I) -/
theorem peg0_nTypeAbbrevDec : ¬ peg0 cmlPEG (nt (mkNT nTypeAbbrevDec) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nType) I) -/
theorem peg0_nType : ¬ peg0 cmlPEG (nt (mkNT nType) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nTyOp) I) -/
theorem peg0_nTyOp : ¬ peg0 cmlPEG (nt (mkNT nTyOp) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nTbase) I) -/
theorem peg0_nTbase : ¬ peg0 cmlPEG (nt (mkNT nTbase) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nStructure) I) -/
theorem peg0_nStructure : ¬ peg0 cmlPEG (nt (mkNT nStructure) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nStructName) I) -/
theorem peg0_nStructName : ¬ peg0 cmlPEG (nt (mkNT nStructName) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nSpecLine) I) -/
theorem peg0_nSpecLine : ¬ peg0 cmlPEG (nt (mkNT nSpecLine) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nRelOps) I) -/
theorem peg0_nRelOps : ¬ peg0 cmlPEG (nt (mkNT nRelOps) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nPType) I) -/
theorem peg0_nPType : ¬ peg0 cmlPEG (nt (mkNT nPType) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nPtuple) I) -/
theorem peg0_nPtuple : ¬ peg0 cmlPEG (nt (mkNT nPtuple) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nPTbase) I) -/
theorem peg0_nPTbase : ¬ peg0 cmlPEG (nt (mkNT nPTbase) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nPEs) I) -/
theorem peg0_nPEs : ¬ peg0 cmlPEG (nt (mkNT nPEs) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nPE) I) -/
theorem peg0_nPE : ¬ peg0 cmlPEG (nt (mkNT nPE) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nPcons) I) -/
theorem peg0_nPcons : ¬ peg0 cmlPEG (nt (mkNT nPcons) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nPbaseList1) I) -/
theorem peg0_nPbaseList1 : ¬ peg0 cmlPEG (nt (mkNT nPbaseList1) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nPbase) I) -/
theorem peg0_nPbase : ¬ peg0 cmlPEG (nt (mkNT nPbase) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nPatternList) I) -/
theorem peg0_nPatternList : ¬ peg0 cmlPEG (nt (mkNT nPatternList) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nPattern) I) -/
theorem peg0_nPattern : ¬ peg0 cmlPEG (nt (mkNT nPattern) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nPas) I) -/
theorem peg0_nPas : ¬ peg0 cmlPEG (nt (mkNT nPas) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nPapp) I) -/
theorem peg0_nPapp : ¬ peg0 cmlPEG (nt (mkNT nPapp) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nOpID) I) -/
theorem peg0_nOpID : ¬ peg0 cmlPEG (nt (mkNT nOpID) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nMultOps) I) -/
theorem peg0_nMultOps : ¬ peg0 cmlPEG (nt (mkNT nMultOps) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nModPath) I) -/
theorem peg0_nModPath : ¬ peg0 cmlPEG (nt (mkNT nModPath) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nListOps) I) -/
theorem peg0_nListOps : ¬ peg0 cmlPEG (nt (mkNT nListOps) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nLetDec) I) -/
theorem peg0_nLetDec : ¬ peg0 cmlPEG (nt (mkNT nLetDec) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nFQV) I) -/
theorem peg0_nFQV : ¬ peg0 cmlPEG (nt (mkNT nFQV) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nFDecl) I) -/
theorem peg0_nFDecl : ¬ peg0 cmlPEG (nt (mkNT nFDecl) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nEtyped) I) -/
theorem peg0_nEtyped : ¬ peg0 cmlPEG (nt (mkNT nEtyped) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nErel) I) -/
theorem peg0_nErel : ¬ peg0 cmlPEG (nt (mkNT nErel) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nEmult) I) -/
theorem peg0_nEmult : ¬ peg0 cmlPEG (nt (mkNT nEmult) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nElogicOR) I) -/
theorem peg0_nElogicOR : ¬ peg0 cmlPEG (nt (mkNT nElogicOR) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nElogicAND) I) -/
theorem peg0_nElogicAND : ¬ peg0 cmlPEG (nt (mkNT nElogicAND) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nEliteral) I) -/
theorem peg0_nEliteral : ¬ peg0 cmlPEG (nt (mkNT nEliteral) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nElistop) I) -/
theorem peg0_nElistop : ¬ peg0 cmlPEG (nt (mkNT nElistop) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nElist1) I) -/
theorem peg0_nElist1 : ¬ peg0 cmlPEG (nt (mkNT nElist1) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nEhandle) I) -/
theorem peg0_nEhandle : ¬ peg0 cmlPEG (nt (mkNT nEhandle) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nEcomp) I) -/
theorem peg0_nEcomp : ¬ peg0 cmlPEG (nt (mkNT nEcomp) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nEbefore) I) -/
theorem peg0_nEbefore : ¬ peg0 cmlPEG (nt (mkNT nEbefore) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nEbase) I) -/
theorem peg0_nEbase : ¬ peg0 cmlPEG (nt (mkNT nEbase) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nEapp) I) -/
theorem peg0_nEapp : ¬ peg0 cmlPEG (nt (mkNT nEapp) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nEadd) I) -/
theorem peg0_nEadd : ¬ peg0 cmlPEG (nt (mkNT nEadd) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nE) I) -/
theorem peg0_nE : ¬ peg0 cmlPEG (nt (mkNT nE) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nDtypeDecl) I) -/
theorem peg0_nDtypeDecl : ¬ peg0 cmlPEG (nt (mkNT nDtypeDecl) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nDType) I) -/
theorem peg0_nDType : ¬ peg0 cmlPEG (nt (mkNT nDType) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nDecl) I) -/
theorem peg0_nDecl : ¬ peg0 cmlPEG (nt (mkNT nDecl) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nDconstructor) I) -/
theorem peg0_nDconstructor : ¬ peg0 cmlPEG (nt (mkNT nDconstructor) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nConstructorName) I) -/
theorem peg0_nConstructorName : ¬ peg0 cmlPEG (nt (mkNT nConstructorName) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nCompOps) I) -/
theorem peg0_nCompOps : ¬ peg0 cmlPEG (nt (mkNT nCompOps) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

/- HOL4: ¬peg0 cmlPEG (nt (mkNT nAddOps) I) -/
theorem peg0_nAddOps : ¬ peg0 cmlPEG (nt (mkNT nAddOps) I) :=
  Aux.MCUPartD.cml_not_peg0 rfl

end cmlPEG
