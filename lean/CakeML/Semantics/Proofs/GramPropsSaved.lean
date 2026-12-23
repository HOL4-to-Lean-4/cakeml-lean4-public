import CakeML.Semantics.Proofs.GramProps
import CakeML.Aux.MCUPartD.Nullable

namespace gramProps
open gram NTproperties

/- HOL4: ¬nullableNT cmlG (mkNT nV) -/
theorem nullable_V : ¬ nullableNT cmlG (mkNT nV) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nUQTyOp) -/
theorem nullable_UQTyOp : ¬ nullableNT cmlG (mkNT nUQTyOp) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nUQConstructorName) -/
theorem nullable_UQConstructorName : ¬ nullableNT cmlG (mkNT nUQConstructorName) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nTyvarN) -/
theorem nullable_TyvarN : ¬ nullableNT cmlG (mkNT nTyvarN) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nTyVarList) -/
theorem nullable_TyVarList : ¬ nullableNT cmlG (mkNT nTyVarList) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nTypeDec) -/
theorem nullable_TypeDec : ¬ nullableNT cmlG (mkNT nTypeDec) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nTypeAbbrevDec) -/
theorem nullable_TypeAbbrevDec : ¬ nullableNT cmlG (mkNT nTypeAbbrevDec) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nType) -/
theorem nullable_Type : ¬ nullableNT cmlG (mkNT nType) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nTyOp) -/
theorem nullable_TyOp : ¬ nullableNT cmlG (mkNT nTyOp) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: nullableNT cmlG (mkNT nTopLevelDecs) -/
theorem nullable_TopLevelDecs : nullableNT cmlG (mkNT nTopLevelDecs) :=
  Aux.MCUPartD.nullable_TopLevelDecs

/- HOL4: nullableNT cmlG (mkNT nTbaseList) -/
theorem nullable_TbaseList : nullableNT cmlG (mkNT nTbaseList) :=
  Aux.MCUPartD.nullable_TbaseList

/- HOL4: ¬nullableNT cmlG (mkNT nTbase) -/
theorem nullable_Tbase : ¬ nullableNT cmlG (mkNT nTbase) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nStructure) -/
theorem nullable_Structure : ¬ nullableNT cmlG (mkNT nStructure) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nStructName) -/
theorem nullable_StructName : ¬ nullableNT cmlG (mkNT nStructName) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nSpecLine) -/
theorem nullable_SpecLine : ¬ nullableNT cmlG (mkNT nSpecLine) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nRelOps) -/
theorem nullable_RelOps : ¬ nullableNT cmlG (mkNT nRelOps) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nPType) -/
theorem nullable_PType : ¬ nullableNT cmlG (mkNT nPType) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nPtuple) -/
theorem nullable_Ptuple : ¬ nullableNT cmlG (mkNT nPtuple) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nPTbase) -/
theorem nullable_PTbase : ¬ nullableNT cmlG (mkNT nPTbase) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: nullableNT cmlG (mkNT nPEsfx) -/
theorem nullable_PEsfx : nullableNT cmlG (mkNT nPEsfx) :=
  Aux.MCUPartD.nullable_PEsfx

/- HOL4: ¬nullableNT cmlG (mkNT nPEs) -/
theorem nullable_PEs : ¬ nullableNT cmlG (mkNT nPEs) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nPE) -/
theorem nullable_PE : ¬ nullableNT cmlG (mkNT nPE) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nPcons) -/
theorem nullable_Pcons : ¬ nullableNT cmlG (mkNT nPcons) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nPConApp) -/
theorem nullable_PConApp : ¬ nullableNT cmlG (mkNT nPConApp) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nPbaseList1) -/
theorem nullable_PbaseList1 : ¬ nullableNT cmlG (mkNT nPbaseList1) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nPbase) -/
theorem nullable_Pbase : ¬ nullableNT cmlG (mkNT nPbase) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nPatternList) -/
theorem nullable_PatternList : ¬ nullableNT cmlG (mkNT nPatternList) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nPattern) -/
theorem nullable_Pattern : ¬ nullableNT cmlG (mkNT nPattern) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nPas) -/
theorem nullable_Pas : ¬ nullableNT cmlG (mkNT nPas) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nPapp) -/
theorem nullable_Papp : ¬ nullableNT cmlG (mkNT nPapp) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nMultOps) -/
theorem nullable_MultOps : ¬ nullableNT cmlG (mkNT nMultOps) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nModPath) -/
theorem nullable_ModPath : ¬ nullableNT cmlG (mkNT nModPath) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nListOps) -/
theorem nullable_ListOps : ¬ nullableNT cmlG (mkNT nListOps) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nLetDec) -/
theorem nullable_LetDec : ¬ nullableNT cmlG (mkNT nLetDec) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nFQV) -/
theorem nullable_FQV : ¬ nullableNT cmlG (mkNT nFQV) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nFDecl) -/
theorem nullable_FDecl : ¬ nullableNT cmlG (mkNT nFDecl) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nEtyped) -/
theorem nullable_Etyped : ¬ nullableNT cmlG (mkNT nEtyped) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nEtuple) -/
theorem nullable_Etuple : ¬ nullableNT cmlG (mkNT nEtuple) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nEseq) -/
theorem nullable_Eseq : ¬ nullableNT cmlG (mkNT nEseq) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nErel) -/
theorem nullable_Erel : ¬ nullableNT cmlG (mkNT nErel) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nEmult) -/
theorem nullable_Emult : ¬ nullableNT cmlG (mkNT nEmult) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nElogicOR) -/
theorem nullable_ElogicOR : ¬ nullableNT cmlG (mkNT nElogicOR) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nElogicAND) -/
theorem nullable_ElogicAND : ¬ nullableNT cmlG (mkNT nElogicAND) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nEliteral) -/
theorem nullable_Eliteral : ¬ nullableNT cmlG (mkNT nEliteral) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nElistop) -/
theorem nullable_Elistop : ¬ nullableNT cmlG (mkNT nElistop) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nElist2) -/
theorem nullable_Elist2 : ¬ nullableNT cmlG (mkNT nElist2) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nElist1) -/
theorem nullable_Elist1 : ¬ nullableNT cmlG (mkNT nElist1) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nEhandle) -/
theorem nullable_Ehandle : ¬ nullableNT cmlG (mkNT nEhandle) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nEcomp) -/
theorem nullable_Ecomp : ¬ nullableNT cmlG (mkNT nEcomp) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nEbefore) -/
theorem nullable_Ebefore : ¬ nullableNT cmlG (mkNT nEbefore) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nEbase) -/
theorem nullable_Ebase : ¬ nullableNT cmlG (mkNT nEbase) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nEapp) -/
theorem nullable_Eapp : ¬ nullableNT cmlG (mkNT nEapp) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nEadd) -/
theorem nullable_Eadd : ¬ nullableNT cmlG (mkNT nEadd) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nE) -/
theorem nullable_E : ¬ nullableNT cmlG (mkNT nE) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nDtypeDecl) -/
theorem nullable_DtypeDecl : ¬ nullableNT cmlG (mkNT nDtypeDecl) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nDType) -/
theorem nullable_DType : ¬ nullableNT cmlG (mkNT nDType) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nDecl) -/
theorem nullable_Decl : ¬ nullableNT cmlG (mkNT nDecl) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nDconstructor) -/
theorem nullable_Dconstructor : ¬ nullableNT cmlG (mkNT nDconstructor) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nConstructorName) -/
theorem nullable_ConstructorName : ¬ nullableNT cmlG (mkNT nConstructorName) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nCompOps) -/
theorem nullable_CompOps : ¬ nullableNT cmlG (mkNT nCompOps) :=
  Aux.MCUPartD.cml_not_nullable rfl

/- HOL4: ¬nullableNT cmlG (mkNT nAddOps) -/
theorem nullable_AddOps : ¬ nullableNT cmlG (mkNT nAddOps) :=
  Aux.MCUPartD.cml_not_nullable rfl

end gramProps
