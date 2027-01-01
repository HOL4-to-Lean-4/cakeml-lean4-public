import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Parsing.CmlPEG
import CakeML.Compiler.Parsing.CmlPEGSaved
import CakeML.Compiler.Parsing.CmlParse
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Prelude.BagExtra
import CakeML.Prelude.BagImage
import CakeML.Prelude.BagOrder
import CakeML.Prelude.BasisOperations
import CakeML.Prelude.Byte
import CakeML.Prelude.CandleLists
import CakeML.Prelude.CardinalSets
import CakeML.Prelude.CollectionOverloads
import CakeML.Prelude.Core
import CakeML.Prelude.Cv
import CakeML.Prelude.CvInference
import CakeML.Prelude.DatatypeSets
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Gcd
import CakeML.Prelude.Grammar
import CakeML.Prelude.Ieee
import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.IndexedListRelations
import CakeML.Prelude.InitialAlgebra
import CakeML.Prelude.Int
import CakeML.Prelude.LazyAppend
import CakeML.Prelude.List
import CakeML.Prelude.Llist
import CakeML.Prelude.LlistExtra
import CakeML.Prelude.Location
import CakeML.Prelude.LogicalOverloads
import CakeML.Prelude.M16Library
import CakeML.Prelude.M18Library
import CakeML.Prelude.M21Library
import CakeML.Prelude.M21LibraryB
import CakeML.Prelude.Multiword
import CakeML.Prelude.Numerals
import CakeML.Prelude.ParserSizes
import CakeML.Prelude.PatternMatches
import CakeML.Prelude.Peg
import CakeML.Prelude.PegExec
import CakeML.Prelude.PredSet
import CakeML.Prelude.PredSetExtra
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.PrimitiveEliminators
import CakeML.Prelude.RatBasis
import CakeML.Prelude.Real
import CakeML.Prelude.Recursion
import CakeML.Prelude.RichList
import CakeML.Prelude.RichListSublist
import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.Specification
import CakeML.Prelude.Sptree
import CakeML.Prelude.String
import CakeML.Prelude.Toto
import CakeML.Prelude.Transfer
import CakeML.Prelude.Translator
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.WordDivision
import CakeML.Prelude.WordHexString
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Ast
import CakeML.Semantics.CmlPtreeConversion
import CakeML.Semantics.Gram
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.TokenUtils
import CakeML.Semantics.Tokens
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg10
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg11
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg12
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg13
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg14
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg15
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg16
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg17
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg18
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg19
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg20
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg7
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg8
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg9
import CakeML.Replay.ParserProofs18
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace parserProg
open HOL
open AstProg (AST_T_TYPE DEC_TYPE EXP_TYPE ID_TYPE LOCS_TYPE OP_TYPE PAT_TYPE)
open ast (ast_t dec exp op pat)
open cmlPEG (bindNT bindNT0 choicel mkNd mk_linfix mktokLf peg_EbaseParen peg_EbaseParenFn peg_StructName peg_TypeDec peg_UQConstructorName peg_V peg_linfix peg_longV pegf pnt ptPapply ptPapply0 seql sumID tokSymP tokeq)
open cmlParse (cml_parse_nTopLevelDecs destResult optlift parse_prog pegresult_bind toks_to_loc)
open cmlPtreeConversion (Eseq_encode EtoPat Long_Short Papply bind_loc dePat destFFIop dest_Conk ifM isConstructor isSymbolicConstructor letFromPat let_dec let_dec_exp maybe_handleRef merge_locsopt mkAst_App mkFun mk_binop optLannot path_to_mods ptree_AndFDecls ptree_ConstructorName ptree_Dconstructor ptree_Decl ptree_Decls ptree_DtypeDecl ptree_Eliteral ptree_Eseq ptree_Expr ptree_Exprlist ptree_FDecl ptree_FQV ptree_LetDec ptree_LetDecs ptree_ModPath ptree_NonETopLevelDecs ptree_Op ptree_OpID ptree_OptTypEqn ptree_PE ptree_PEs ptree_PEsfx ptree_PTbase ptree_PType ptree_Pattern ptree_PbaseList1 ptree_Plist ptree_SignatureValue ptree_SpecLine ptree_SpeclineList ptree_StructName ptree_Structure ptree_TbaseList ptree_TopLevelDecs ptree_Tyop ptree_Type ptree_TypeAbbrevDec ptree_TypeDec ptree_TypeList1 ptree_TypeName ptree_Typelist2 ptree_TyvarN ptree_UQConstructorName ptree_UQTyop ptree_V ptree_linfix singleSymP strip_loc_expr to_locs tokcheck tokcheckl tuplify)
open from_wordProg (LOCATION_LOCS_TYPE)
open gram (MMLnonT isLongModidT validAddSym validListSym validModName validModPath validMultSym validPrefixSym validRelSym)
open grammar (parsetree ptree_list_loc ptree_loc symbol)
open hol_baseProg (GRAMMAR_PARSETREE_TYPE GRAMMAR_SYMBOL_TYPE)
open lexerProg (TOKENS_PATH_TYPE TOKENS_TOKEN_TYPE)
open location (locsle merge_list_locs merge_locs unknown_loc)
open ml_translator (Arrow BOOL CHAR EqualityType INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE)
open mlstring (mlstring)
open peg (MAXerr optmax pegresult pegsym sloc)
open pegexec (evalcase kont poplist_aux poplistval)
open semanticPrimitives (v)
open std_prelude (OPTION_TYPE SUM_TYPE)
open tokenUtils (destAlphaT destCharT destFFIT destIntT destLf destLongidT destStringT destSymbolT destTOK destTyvarPT destWordT isAlphaSym isCharT isInt isLongidT isString isTyvarT isWordT)
open tokens (path token)

/- HOL4: (LIST_TYPE CHAR --> BOOL) validRelSym validrelsym_v -/
theorem validrelsym_v_thm : Arrow (LIST_TYPE CHAR) BOOL validRelSym validrelsym_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> BOOL) validPrefixSym validprefixsym_v -/
theorem validprefixsym_v_thm : Arrow (LIST_TYPE CHAR) BOOL validPrefixSym validprefixsym_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> BOOL) validMultSym validmultsym_v -/
theorem validmultsym_v_thm : Arrow (LIST_TYPE CHAR) BOOL validMultSym validmultsym_v := by replayed

/- HOL4: (TOKENS_PATH_TYPE --> BOOL) validModPath validmodpath_v -/
theorem validmodpath_v_thm : Arrow TOKENS_PATH_TYPE BOOL validModPath validmodpath_v := by replayed

/- HOL4: (STRING_TYPE --> BOOL) validModName validmodname_v -/
theorem validmodname_v_thm : Arrow STRING_TYPE BOOL validModName validmodname_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> BOOL) validListSym validlistsym_v -/
theorem validlistsym_v_thm : Arrow (LIST_TYPE CHAR) BOOL validListSym validlistsym_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> BOOL) validAddSym validaddsym_v -/
theorem validaddsym_v_thm : Arrow (LIST_TYPE CHAR) BOOL validAddSym validaddsym_v := by replayed

/- HOL4: LOCATION_LOCS_TYPE unknown_loc unknown_loc_v -/
theorem unknown_loc_v_thm : LOCATION_LOCS_TYPE unknown_loc unknown_loc_v := by replayed

/- HOL4: (LIST_TYPE AST_T_TYPE --> OPTION_TYPE AST_T_TYPE) tuplify tuplify_v -/
theorem tuplify_v_thm : Arrow (LIST_TYPE AST_T_TYPE) (OPTION_TYPE AST_T_TYPE) tuplify tuplify_v := by replayed

/- HOL4: (PEG_PEGSYM_TYPE a b (LIST_TYPE c) d --> PEG_PEGSYM_TYPE a b (LIST_TYPE c) d) try try_v -/
theorem try_v_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (d : δ → v → Prop) :
    Arrow (PEG_PEGSYM_TYPE a b (LIST_TYPE c) d) (PEG_PEGSYM_TYPE a b (LIST_TYPE c) d) cmlPEG.try try_v := by replayed

/- HOL4: ((STRING_TYPE --> BOOL) -->
   PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE a
     (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) b) tokSymP toksymp_v -/
theorem toksymp_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow STRING_TYPE BOOL)
      (PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE a
        (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) b)
      tokSymP toksymp_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE a LOCATION_LOCS_TYPE) --> LOCATION_LOCS_TYPE) toks_to_loc toks_to_loc_v -/
theorem toks_to_loc_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE a LOCATION_LOCS_TYPE)) LOCATION_LOCS_TYPE toks_to_loc toks_to_loc_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE -->
   PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE a
     (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) b) tokeq tokeq_v -/
theorem tokeq_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow TOKENS_TOKEN_TYPE
      (PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE a
        (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) b)
      tokeq tokeq_v := by replayed

/- HOL4: [.] ⊢ (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a b c) --> LIST_TYPE a --> BOOL) tokcheckl tokcheckl_v -/
theorem tokcheckl_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    EqualityType a → Arrow (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a b c)) (Arrow (LIST_TYPE a) BOOL) tokcheckl tokcheckl_v := by replayed

/- HOL4: [.] ⊢ (GRAMMAR_PARSETREE_TYPE a b c --> a --> BOOL) tokcheck tokcheck_v -/
theorem tokcheck_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    EqualityType a → Arrow (GRAMMAR_PARSETREE_TYPE a b c) (Arrow a BOOL) tokcheck tokcheck_v := by replayed

/- HOL4: (LOCATION_LOCS_TYPE --> LOCS_TYPE) to_locs to_locs_1_v -/
theorem to_locs_1_v_thm : Arrow LOCATION_LOCS_TYPE LOCS_TYPE to_locs to_locs_1_v := by replayed

/- HOL4: (SUM_TYPE a a --> a) sumID sumid_v -/
theorem sumid_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) : Arrow (SUM_TYPE a a) a sumID sumid_v := by replayed

/- HOL4: (EXP_TYPE --> PAIR_TYPE EXP_TYPE (OPTION_TYPE LOCS_TYPE)) strip_loc_expr strip_loc_expr_v -/
theorem strip_loc_expr_v_thm :
    Arrow EXP_TYPE (PAIR_TYPE EXP_TYPE (OPTION_TYPE LOCS_TYPE)) strip_loc_expr strip_loc_expr_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE a LOCATION_LOCS_TYPE) --> LOCATION_LOCS_TYPE) sloc sloc_v -/
theorem sloc_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE a LOCATION_LOCS_TYPE)) LOCATION_LOCS_TYPE sloc sloc_v := by replayed

/- HOL4: ((STRING_TYPE --> BOOL) --> LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE b c) -->
   OPTION_TYPE (ID_TYPE a STRING_TYPE)) singleSymP singlesymp_v -/
theorem singlesymp_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    Arrow (Arrow STRING_TYPE BOOL)
      (Arrow (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE b c)) (OPTION_TYPE (ID_TYPE a STRING_TYPE))) singleSymP
      singlesymp_v := by replayed

/- HOL4: (LIST_TYPE (PEG_PEGSYM_TYPE a b (LIST_TYPE c) d) --> (LIST_TYPE c --> LIST_TYPE c) -->
   PEG_PEGSYM_TYPE a b (LIST_TYPE c) d) seql seql_v -/
theorem seql_v_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (d : δ → v → Prop) :
    Arrow (LIST_TYPE (PEG_PEGSYM_TYPE a b (LIST_TYPE c) d))
      (Arrow (Arrow (LIST_TYPE c) (LIST_TYPE c)) (PEG_PEGSYM_TYPE a b (LIST_TYPE c) d)) seql seql_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE STRING_TYPE) ptree_V ptree_v_v -/
theorem ptree_v_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE STRING_TYPE) ptree_V ptree_v_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE STRING_TYPE) ptree_UQTyop ptree_uqtyop_v -/
theorem ptree_uqtyop_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE STRING_TYPE) ptree_UQTyop
      ptree_uqtyop_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE STRING_TYPE) ptree_UQConstructorName
    ptree_uqconstructorname_v -/
theorem ptree_uqconstructorname_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE STRING_TYPE) ptree_UQConstructorName
      ptree_uqconstructorname_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE STRING_TYPE) ptree_TyvarN ptree_tyvarn_v -/
theorem ptree_tyvarn_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE STRING_TYPE) ptree_TyvarN
      ptree_tyvarn_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) STRING_TYPE)) ptree_TypeName ptree_typename_v -/
theorem ptree_typename_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) STRING_TYPE)) ptree_TypeName ptree_typename_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE (LIST_TYPE AST_T_TYPE)) ptree_Typelist2
    ptree_typelist2_v -/
theorem ptree_typelist2_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE (LIST_TYPE AST_T_TYPE))
      ptree_Typelist2 ptree_typelist2_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE (LIST_TYPE AST_T_TYPE)) ptree_TypeList1
    ptree_typelist1_v -/
theorem ptree_typelist1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE (LIST_TYPE AST_T_TYPE))
      ptree_TypeList1 ptree_typelist1_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE
     (LIST_TYPE
        (PAIR_TYPE (LIST_TYPE STRING_TYPE)
           (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))))) ptree_TypeDec
    ptree_typedec_v -/
theorem ptree_typedec_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE
        (LIST_TYPE
          (PAIR_TYPE (LIST_TYPE STRING_TYPE)
            (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE)))))))
      ptree_TypeDec ptree_typedec_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE --> OPTION_TYPE DEC_TYPE)
    ptree_TypeAbbrevDec ptree_typeabbrevdec_v -/
theorem ptree_typeabbrevdec_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) (OPTION_TYPE DEC_TYPE)
      ptree_TypeAbbrevDec ptree_typeabbrevdec_v := by replayed

/- HOL4: (GRAM_MMLNONT_TYPE --> GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE AST_T_TYPE)
    ptree_Type ptree_type_v -/
theorem ptree_type_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow GRAM_MMLNONT_TYPE
      (Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE AST_T_TYPE)) ptree_Type
      ptree_type_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))
    ptree_Tyop ptree_tyop_v -/
theorem ptree_tyop_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))
      ptree_Tyop ptree_tyop_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE --> OPTION_TYPE (LIST_TYPE DEC_TYPE))
    ptree_TopLevelDecs ptree_topleveldecs_v -/
theorem ptree_topleveldecs_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE (LIST_TYPE DEC_TYPE)) ptree_TopLevelDecs ptree_topleveldecs_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE (LIST_TYPE AST_T_TYPE)) ptree_TbaseList
    ptree_tbaselist_v -/
theorem ptree_tbaselist_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE (LIST_TYPE AST_T_TYPE))
      ptree_TbaseList ptree_tbaselist_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE --> OPTION_TYPE DEC_TYPE)
    ptree_Structure ptree_structure_v -/
theorem ptree_structure_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) (OPTION_TYPE DEC_TYPE)
      cmlPtreeConversion.ptree_Structure ptree_structure_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE STRING_TYPE) ptree_StructName
    ptree_structname_v -/
theorem ptree_structname_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE STRING_TYPE) ptree_StructName
      ptree_structname_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE --> OPTION_TYPE UNIT_TYPE)
    ptree_SpeclineList ptree_speclinelist_v -/
theorem ptree_speclinelist_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) (OPTION_TYPE UNIT_TYPE)
      ptree_SpeclineList ptree_speclinelist_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE --> OPTION_TYPE UNIT_TYPE)
    ptree_SpecLine ptree_specline_v -/
theorem ptree_specline_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) (OPTION_TYPE UNIT_TYPE)
      ptree_SpecLine ptree_specline_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE --> OPTION_TYPE UNIT_TYPE)
    ptree_SignatureValue ptree_signaturevalue_v -/
theorem ptree_signaturevalue_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) (OPTION_TYPE UNIT_TYPE)
      ptree_SignatureValue ptree_signaturevalue_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE (LIST_TYPE AST_T_TYPE)) ptree_PType
    ptree_ptype_v -/
theorem ptree_ptype_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE (LIST_TYPE AST_T_TYPE)) ptree_PType
      ptree_ptype_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE AST_T_TYPE) ptree_PTbase ptree_ptbase_v -/
theorem ptree_ptbase_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE AST_T_TYPE) ptree_PTbase
      ptree_ptbase_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE (LIST_TYPE PAT_TYPE)) ptree_Plist
    ptree_plist_v -/
theorem ptree_plist_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE (LIST_TYPE PAT_TYPE)) ptree_Plist
      ptree_plist_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE (PAIR_TYPE BOOL (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE)))) ptree_PEsfx ptree_pesfx_v -/
theorem ptree_pesfx_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE (PAIR_TYPE BOOL (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE)))) ptree_PEsfx ptree_pesfx_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE))) ptree_PEs ptree_pes_v -/
theorem ptree_pes_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE))) ptree_PEs ptree_pes_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE (PAIR_TYPE EXP_TYPE (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE)))) ptree_PE ptree_pe_v -/
theorem ptree_pe_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE (PAIR_TYPE EXP_TYPE (LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE)))) ptree_PE ptree_pe_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE (LIST_TYPE PAT_TYPE)) ptree_PbaseList1
    ptree_pbaselist1_v -/
theorem ptree_pbaselist1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE (LIST_TYPE PAT_TYPE))
      ptree_PbaseList1 ptree_pbaselist1_v := by replayed

/- HOL4: (GRAM_MMLNONT_TYPE --> GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE PAT_TYPE)
    ptree_Pattern ptree_pattern_v -/
theorem ptree_pattern_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow GRAM_MMLNONT_TYPE (Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE PAT_TYPE))
      ptree_Pattern ptree_pattern_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE (OPTION_TYPE AST_T_TYPE))
    ptree_OptTypEqn ptree_opttypeqn_v -/
theorem ptree_opttypeqn_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE (OPTION_TYPE AST_T_TYPE))
      ptree_OptTypEqn ptree_opttypeqn_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE EXP_TYPE) ptree_OpID ptree_opid_v -/
theorem ptree_opid_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE EXP_TYPE) ptree_OpID ptree_opid_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE b --> OPTION_TYPE (ID_TYPE a STRING_TYPE)) ptree_Op
    ptree_op_v -/
theorem ptree_op_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE b) (OPTION_TYPE (ID_TYPE a STRING_TYPE)) ptree_Op
      ptree_op_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE --> OPTION_TYPE (LIST_TYPE DEC_TYPE))
    ptree_NonETopLevelDecs ptree_nonetopleveldecs_v -/
theorem ptree_nonetopleveldecs_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE (LIST_TYPE DEC_TYPE)) ptree_NonETopLevelDecs ptree_nonetopleveldecs_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE (LIST_TYPE STRING_TYPE)) ptree_ModPath
    ptree_modpath_v -/
theorem ptree_modpath_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE (LIST_TYPE STRING_TYPE))
      ptree_ModPath ptree_modpath_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE b c a --> a) ptree_loc ptree_loc_v -/
theorem ptree_loc_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE b c a) a ptree_loc ptree_loc_v := by replayed

/- HOL4: (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a b LOCATION_LOCS_TYPE) --> LOCATION_LOCS_TYPE) ptree_list_loc ptree_list_loc_v -/
theorem ptree_list_loc_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a b LOCATION_LOCS_TYPE)) LOCATION_LOCS_TYPE ptree_list_loc ptree_list_loc_v := by replayed

/- HOL4: (GRAM_MMLNONT_TYPE --> TOKENS_TOKEN_TYPE -->
   (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE --> OPTION_TYPE a) -->
   GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE --> OPTION_TYPE (LIST_TYPE a))
    ptree_linfix ptree_linfix_v -/
theorem ptree_linfix_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow GRAM_MMLNONT_TYPE
      (Arrow TOKENS_TOKEN_TYPE
        (Arrow (Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) (OPTION_TYPE a))
          (Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
            (OPTION_TYPE (LIST_TYPE a)))))
      ptree_linfix ptree_linfix_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE (LIST_TYPE CMLPTREECONVERSION_LET_DEC_TYPE)) ptree_LetDecs ptree_letdecs_v -/
theorem ptree_letdecs_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE (LIST_TYPE CMLPTREECONVERSION_LET_DEC_TYPE)) ptree_LetDecs ptree_letdecs_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE CMLPTREECONVERSION_LET_DEC_TYPE) ptree_LetDec ptree_letdec_v -/
theorem ptree_letdec_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE CMLPTREECONVERSION_LET_DEC_TYPE) ptree_LetDec ptree_letdec_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))
    ptree_FQV ptree_fqv_v -/
theorem ptree_fqv_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))
      ptree_FQV ptree_fqv_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE))) ptree_FDecl ptree_fdecl_v -/
theorem ptree_fdecl_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE))) ptree_FDecl ptree_fdecl_v := by replayed

/- HOL4: (GRAM_MMLNONT_TYPE --> GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE (LIST_TYPE EXP_TYPE)) ptree_Exprlist ptree_exprlist_v -/
theorem ptree_exprlist_v_thm :
    Arrow GRAM_MMLNONT_TYPE
      (Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
        (OPTION_TYPE (LIST_TYPE EXP_TYPE)))
      ptree_Exprlist ptree_exprlist_v := by replayed

/- HOL4: (GRAM_MMLNONT_TYPE --> GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE EXP_TYPE) ptree_Expr ptree_expr_v -/
theorem ptree_expr_v_thm :
    Arrow GRAM_MMLNONT_TYPE
      (Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) (OPTION_TYPE EXP_TYPE))
      ptree_Expr ptree_expr_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE --> OPTION_TYPE (LIST_TYPE EXP_TYPE))
    ptree_Eseq ptree_eseq_v -/
theorem ptree_eseq_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE (LIST_TYPE EXP_TYPE)) ptree_Eseq ptree_eseq_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE
     (PAIR_TYPE (LIST_TYPE STRING_TYPE)
        (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE)))))) ptree_DtypeDecl
    ptree_dtypedecl_v -/
theorem ptree_dtypedecl_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE
        (PAIR_TYPE (LIST_TYPE STRING_TYPE)
          (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))))
      ptree_DtypeDecl ptree_dtypedecl_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE
     (PAIR_TYPE (LIST_TYPE STRING_TYPE)
        (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE)))))) ptree_DtypeDecl
    ptree_dtypedecl_1_v -/
theorem ptree_dtypedecl_1_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE
        (PAIR_TYPE (LIST_TYPE STRING_TYPE)
          (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))))
      ptree_DtypeDecl ptree_dtypedecl_1_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE --> OPTION_TYPE (LIST_TYPE DEC_TYPE))
    ptree_Decls ptree_decls_v -/
theorem ptree_decls_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE (LIST_TYPE DEC_TYPE)) cmlPtreeConversion.ptree_Decls ptree_decls_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE --> OPTION_TYPE DEC_TYPE) ptree_Decl
    ptree_decl_v -/
theorem ptree_decl_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) (OPTION_TYPE DEC_TYPE)
      ptree_Decl ptree_decl_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a -->
   OPTION_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))) ptree_Dconstructor ptree_dconstructor_v -/
theorem ptree_dconstructor_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a)
      (OPTION_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))) ptree_Dconstructor ptree_dconstructor_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))
    ptree_ConstructorName ptree_constructorname_v -/
theorem ptree_constructorname_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE))
      ptree_ConstructorName ptree_constructorname_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   OPTION_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)))) ptree_AndFDecls ptree_andfdecls_v -/
theorem ptree_andfdecls_v_thm :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (OPTION_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)))) ptree_AndFDecls ptree_andfdecls_v := by replayed

/- HOL4: (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) -->
   LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) ptPapply ptpapply_v -/
theorem ptpapply_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE))
      (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) ptPapply ptpapply_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE -->
   LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) -->
   LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) ptPapply0 ptpapply0_v -/
theorem ptpapply0_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)
      (Arrow (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE))
        (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)))
      ptPapply0 ptpapply0_v := by replayed

/- HOL4: ((LIST_TYPE a --> a) --> LIST_TYPE (OPTION_TYPE a) --> LIST_TYPE (OPTION_TYPE a)) poplistval poplistval_v -/
theorem poplistval_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow (LIST_TYPE a) a) (Arrow (LIST_TYPE (OPTION_TYPE a)) (LIST_TYPE (OPTION_TYPE a))) poplistval poplistval_v := by replayed

/- HOL4: (LIST_TYPE a --> LIST_TYPE (OPTION_TYPE a) --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE (OPTION_TYPE a))) poplist_aux
    poplist_aux_v -/
theorem poplist_aux_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE (OPTION_TYPE a)) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE (OPTION_TYPE a))))
      poplist_aux poplist_aux_v := by replayed

/- HOL4: (GRAM_MMLNONT_TYPE --> PEG_PEGSYM_TYPE a GRAM_MMLNONT_TYPE b c) pnt pnt_v -/
theorem pnt_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow GRAM_MMLNONT_TYPE (PEG_PEGSYM_TYPE a GRAM_MMLNONT_TYPE b c) pnt pnt_v := by replayed

/- HOL4: ((LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE) -->
    PEG_PEGRESULT_TYPE (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) a (LIST_TYPE CHAR)) -->
   (a --> LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE) -->
    PEG_PEGRESULT_TYPE (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) b (LIST_TYPE CHAR)) -->
   LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE) -->
   PEG_PEGRESULT_TYPE (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) b (LIST_TYPE CHAR)) pegresult_bind
    pegresult_bind_v -/
theorem pegresult_bind_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow
      (Arrow (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE))
        (PEG_PEGRESULT_TYPE (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) a (LIST_TYPE CHAR)))
      (Arrow
        (Arrow a
          (Arrow (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE))
            (PEG_PEGRESULT_TYPE (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) b (LIST_TYPE CHAR))))
        (Arrow (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE))
          (PEG_PEGRESULT_TYPE (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) b (LIST_TYPE CHAR))))
      pegresult_bind pegresult_bind_v := by replayed

/- HOL4: (PEG_PEGSYM_TYPE a b (LIST_TYPE c) d --> (LIST_TYPE c --> LIST_TYPE c) --> PEG_PEGSYM_TYPE a b (LIST_TYPE c) d) pegf
    pegf_v -/
theorem pegf_v_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (d : δ → v → Prop) :
    Arrow (PEG_PEGSYM_TYPE a b (LIST_TYPE c) d)
      (Arrow (Arrow (LIST_TYPE c) (LIST_TYPE c)) (PEG_PEGSYM_TYPE a b (LIST_TYPE c) d)) pegf pegf_v := by replayed

/- HOL4: PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE a
    (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) b peg_V peg_v_v -/
theorem peg_v_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE a
      (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) b peg_V peg_v_v := by replayed

/- HOL4: PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE a
    (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) b peg_UQConstructorName
    peg_uqconstructorname_v -/
theorem peg_uqconstructorname_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE a
      (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) b peg_UQConstructorName
      peg_uqconstructorname_v := by replayed

/- HOL4: PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE
    (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) a peg_TypeDec
    peg_typedec_v -/
theorem peg_typedec_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE
      (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) a peg_TypeDec
      peg_typedec_v := by replayed

/- HOL4: PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE a
    (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) b peg_StructName
    peg_structname_v -/
theorem peg_structname_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE a
      (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) b peg_StructName
      peg_structname_v := by replayed

/- HOL4: PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE a
    (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) b peg_longV peg_longv_v -/
theorem peg_longv_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE a
      (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) b peg_longV peg_longv_v := by replayed

/- HOL4: (SUM_TYPE d NUM --> PEG_PEGSYM_TYPE a b (LIST_TYPE (GRAMMAR_PARSETREE_TYPE c d LOCATION_LOCS_TYPE)) e -->
   PEG_PEGSYM_TYPE a b (LIST_TYPE (GRAMMAR_PARSETREE_TYPE c d LOCATION_LOCS_TYPE)) e -->
   PEG_PEGSYM_TYPE a b (LIST_TYPE (GRAMMAR_PARSETREE_TYPE c d LOCATION_LOCS_TYPE)) e) peg_linfix peg_linfix_v -/
theorem peg_linfix_v_thm {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] (d : δ → v → Prop) (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (e : ε → v → Prop) :
    Arrow (SUM_TYPE d NUM)
      (Arrow (PEG_PEGSYM_TYPE a b (LIST_TYPE (GRAMMAR_PARSETREE_TYPE c d LOCATION_LOCS_TYPE)) e)
        (Arrow (PEG_PEGSYM_TYPE a b (LIST_TYPE (GRAMMAR_PARSETREE_TYPE c d LOCATION_LOCS_TYPE)) e)
          (PEG_PEGSYM_TYPE a b (LIST_TYPE (GRAMMAR_PARSETREE_TYPE c d LOCATION_LOCS_TYPE)) e)))
      peg_linfix peg_linfix_v := by replayed

/- HOL4: (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) -->
   LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) peg_EbaseParenFn
    peg_ebaseparenfn_v -/
theorem peg_ebaseparenfn_v_thm :
    Arrow (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE))
      (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) peg_EbaseParenFn
      peg_ebaseparenfn_v := by replayed

/- HOL4: PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE
    (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) a peg_EbaseParen
    peg_ebaseparen_v -/
theorem peg_ebaseparen_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    PEG_PEGSYM_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE
      (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) a peg_EbaseParen
      peg_ebaseparen_v := by replayed

/- HOL4: (SUM_TYPE GRAM_MMLNONT_TYPE NUM -->
   PEGEXEC_KONT_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE
     (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) (LIST_TYPE CHAR) -->
   PEGEXEC_KONT_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE
     (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) (LIST_TYPE CHAR) -->
   (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) -->
    LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) -->
   LIST_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE (LIST_TYPE CHAR)) -->
   OPTION_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE (LIST_TYPE CHAR)) -->
   LIST_TYPE (OPTION_TYPE (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE))) -->
   LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE) -->
   PEGEXEC_EVALCASE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE
     (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) (LIST_TYPE CHAR))
    peg_cml_rules peg_cml_rules_v -/
theorem peg_cml_rules_v_thm :
    Arrow (SUM_TYPE GRAM_MMLNONT_TYPE NUM)
      (Arrow
        (PEGEXEC_KONT_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE
          (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) (LIST_TYPE CHAR))
        (Arrow
          (PEGEXEC_KONT_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE
            (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) (LIST_TYPE CHAR))
          (Arrow
            (Arrow (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE))
              (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)))
            (Arrow (LIST_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE (LIST_TYPE CHAR)))
              (Arrow (OPTION_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE (LIST_TYPE CHAR)))
                (Arrow
                  (LIST_TYPE
                    (OPTION_TYPE
                      (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE))))
                  (Arrow (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE))
                    (PEGEXEC_EVALCASE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE
                      (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE))
                      (LIST_TYPE CHAR)))))))))
      peg_cml_rules peg_cml_rules_v := by replayed

/- HOL4: (TOKENS_PATH_TYPE --> LIST_TYPE STRING_TYPE) path_to_mods path_to_mods_v -/
theorem path_to_mods_v_thm : Arrow TOKENS_PATH_TYPE (LIST_TYPE STRING_TYPE) path_to_mods path_to_mods_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE) -->
   PEG_PEGRESULT_TYPE (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) (LIST_TYPE DEC_TYPE) (LIST_TYPE CHAR))
    parse_prog parse_prog_v -/
theorem parse_prog_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE))
      (PEG_PEGRESULT_TYPE (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) (LIST_TYPE DEC_TYPE)
        (LIST_TYPE CHAR))
      parse_prog parse_prog_v := by replayed

/- HOL4: (PAT_TYPE --> PAT_TYPE --> PAT_TYPE) Papply papply_v -/
theorem papply_v_thm : Arrow PAT_TYPE (Arrow PAT_TYPE PAT_TYPE) Papply papply_v := by replayed

/- HOL4: ((a --> a --> a) --> OPTION_TYPE a --> OPTION_TYPE a --> OPTION_TYPE a) optmax optmax_v -/
theorem optmax_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a a)) (Arrow (OPTION_TYPE a) (Arrow (OPTION_TYPE a) (OPTION_TYPE a))) optmax optmax_v := by replayed

/- HOL4: (OPTION_TYPE a --> LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE) -->
   PEG_PEGRESULT_TYPE (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) a (LIST_TYPE CHAR)) optlift optlift_v -/
theorem optlift_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (OPTION_TYPE a)
      (Arrow (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE))
        (PEG_PEGRESULT_TYPE (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) a (LIST_TYPE CHAR)))
      optlift optlift_v := by replayed

/- HOL4: (OPTION_TYPE LOCS_TYPE --> EXP_TYPE --> EXP_TYPE) optLannot optlannot_v -/
theorem optlannot_v_thm : Arrow (OPTION_TYPE LOCS_TYPE) (Arrow EXP_TYPE EXP_TYPE) optLannot optlannot_v := by replayed

/- HOL4: (BOOL --> OPTION_TYPE UNIT_TYPE) assert option_guard_v -/
theorem option_guard_v_thm : Arrow BOOL (OPTION_TYPE UNIT_TYPE) OPTION_GUARD option_guard_v := by replayed

/- HOL4: (OPTION_TYPE a --> OPTION_TYPE a --> OPTION_TYPE a) OPTION_CHOICE option_choice_v -/
theorem option_choice_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (OPTION_TYPE a) (Arrow (OPTION_TYPE a) (OPTION_TYPE a)) OPTION_CHOICE option_choice_v := by replayed

/- HOL4: (LIST_TYPE a --> OPTION_TYPE a) oHD ohd_v -/
theorem ohd_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) : Arrow (LIST_TYPE a) (OPTION_TYPE a) oHD ohd_v := by replayed

/- HOL4: (PAIR_TYPE TOKENS_TOKEN_TYPE a --> LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a)) mktokLf
    mktoklf_v -/
theorem mktoklf_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (PAIR_TYPE TOKENS_TOKEN_TYPE a) (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a))
      mktokLf mktoklf_v := by replayed

/- HOL4: (SUM_TYPE b NUM --> LIST_TYPE (GRAMMAR_PARSETREE_TYPE a b LOCATION_LOCS_TYPE) -->
   GRAMMAR_PARSETREE_TYPE a b LOCATION_LOCS_TYPE) mkNd mknd_v -/
theorem mknd_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (SUM_TYPE b NUM)
      (Arrow (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a b LOCATION_LOCS_TYPE)) (GRAMMAR_PARSETREE_TYPE a b LOCATION_LOCS_TYPE))
      mkNd mknd_v := by replayed

/- HOL4: (PAT_TYPE --> EXP_TYPE --> EXP_TYPE) mkFun mkfun_v -/
theorem mkfun_v_thm : Arrow PAT_TYPE (Arrow EXP_TYPE EXP_TYPE) mkFun mkfun_v := by replayed

/- HOL4: (EXP_TYPE --> EXP_TYPE --> EXP_TYPE) mkAst_App mkast_app_v -/
theorem mkast_app_v_thm : Arrow EXP_TYPE (Arrow EXP_TYPE EXP_TYPE) mkAst_App mkast_app_v := by replayed

/- HOL4: (SUM_TYPE b NUM --> GRAMMAR_PARSETREE_TYPE a b LOCATION_LOCS_TYPE -->
   LIST_TYPE (GRAMMAR_PARSETREE_TYPE a b LOCATION_LOCS_TYPE) --> GRAMMAR_PARSETREE_TYPE a b LOCATION_LOCS_TYPE)
    mk_linfix mk_linfix_v -/
theorem mk_linfix_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (SUM_TYPE b NUM)
      (Arrow (GRAMMAR_PARSETREE_TYPE a b LOCATION_LOCS_TYPE)
        (Arrow (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a b LOCATION_LOCS_TYPE))
          (GRAMMAR_PARSETREE_TYPE a b LOCATION_LOCS_TYPE)))
      mk_linfix mk_linfix_v := by replayed

/- HOL4: (ID_TYPE STRING_TYPE STRING_TYPE --> EXP_TYPE --> EXP_TYPE --> EXP_TYPE) mk_binop mk_binop_v -/
theorem mk_binop_v_thm :
    Arrow (ID_TYPE STRING_TYPE STRING_TYPE) (Arrow EXP_TYPE (Arrow EXP_TYPE EXP_TYPE)) mk_binop mk_binop_v := by replayed

/- HOL4: (OPTION_TYPE LOCS_TYPE --> OPTION_TYPE LOCS_TYPE --> OPTION_TYPE LOCS_TYPE) merge_locsopt merge_locsopt_v -/
theorem merge_locsopt_v_thm :
    Arrow (OPTION_TYPE LOCS_TYPE) (Arrow (OPTION_TYPE LOCS_TYPE) (OPTION_TYPE LOCS_TYPE)) merge_locsopt merge_locsopt_v := by replayed

/- HOL4: (LOCATION_LOCS_TYPE --> LOCATION_LOCS_TYPE --> LOCATION_LOCS_TYPE) merge_locs merge_locs_v -/
theorem merge_locs_v_thm :
    Arrow LOCATION_LOCS_TYPE (Arrow LOCATION_LOCS_TYPE LOCATION_LOCS_TYPE) merge_locs merge_locs_v := by replayed

/- HOL4: (LIST_TYPE LOCATION_LOCS_TYPE --> LOCATION_LOCS_TYPE) merge_list_locs merge_list_locs_v -/
theorem merge_list_locs_v_thm :
    Arrow (LIST_TYPE LOCATION_LOCS_TYPE) LOCATION_LOCS_TYPE merge_list_locs merge_list_locs_v := by replayed

/- HOL4: (PAT_TYPE --> PAT_TYPE) maybe_handleRef maybe_handleref_v -/
theorem maybe_handleref_v_thm : Arrow PAT_TYPE PAT_TYPE maybe_handleRef maybe_handleref_v := by replayed

/- HOL4: (PAIR_TYPE LOCATION_LOCS_TYPE a --> PAIR_TYPE LOCATION_LOCS_TYPE a --> PAIR_TYPE LOCATION_LOCS_TYPE a) MAXerr maxerr_v -/
theorem maxerr_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (PAIR_TYPE LOCATION_LOCS_TYPE a) (Arrow (PAIR_TYPE LOCATION_LOCS_TYPE a) (PAIR_TYPE LOCATION_LOCS_TYPE a))
      MAXerr maxerr_v := by replayed

/- HOL4: (TOKENS_PATH_TYPE --> STRING_TYPE --> ID_TYPE STRING_TYPE STRING_TYPE) Long_Short long_short_v -/
theorem long_short_v_thm :
    Arrow TOKENS_PATH_TYPE (Arrow STRING_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) Long_Short long_short_v := by replayed

/- HOL4: (LOCATION_LOCS_TYPE --> LOCATION_LOCS_TYPE --> BOOL) locsle locsle_v -/
theorem locsle_v_thm : Arrow LOCATION_LOCS_TYPE (Arrow LOCATION_LOCS_TYPE BOOL) locsle locsle_v := by replayed

/- HOL4: (PAT_TYPE --> EXP_TYPE --> EXP_TYPE --> EXP_TYPE) letFromPat letfrompat_v -/
theorem letfrompat_v_thm : Arrow PAT_TYPE (Arrow EXP_TYPE (Arrow EXP_TYPE EXP_TYPE)) letFromPat letfrompat_v := by replayed

/- HOL4: (CMLPTREECONVERSION_LET_DEC_TYPE --> EXP_TYPE --> EXP_TYPE) let_dec_exp let_dec_exp_v -/
theorem let_dec_exp_v_thm :
    Arrow CMLPTREECONVERSION_LET_DEC_TYPE (Arrow EXP_TYPE EXP_TYPE) let_dec_exp let_dec_exp_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> BOOL) isWordT iswordt_v -/
theorem iswordt_v_thm : Arrow TOKENS_TOKEN_TYPE BOOL isWordT iswordt_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> BOOL) isTyvarT istyvart_v -/
theorem istyvart_v_thm : Arrow TOKENS_TOKEN_TYPE BOOL isTyvarT istyvart_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> OPTION_TYPE BOOL) isSymbolicConstructor issymbolicconstructor_v -/
theorem issymbolicconstructor_v_thm :
    Arrow (LIST_TYPE CHAR) (OPTION_TYPE BOOL) isSymbolicConstructor issymbolicconstructor_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> BOOL) isString isstring_v -/
theorem isstring_v_thm : Arrow TOKENS_TOKEN_TYPE BOOL isString isstring_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> BOOL) isLongModidT islongmodidt_v -/
theorem islongmodidt_v_thm : Arrow TOKENS_TOKEN_TYPE BOOL isLongModidT islongmodidt_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> BOOL) isLongidT islongidt_v -/
theorem islongidt_v_thm : Arrow TOKENS_TOKEN_TYPE BOOL isLongidT islongidt_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> BOOL) isInt isint_v -/
theorem isint_v_thm : Arrow TOKENS_TOKEN_TYPE BOOL isInt isint_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> OPTION_TYPE BOOL) isConstructor isconstructor_v -/
theorem isconstructor_v_thm : Arrow (LIST_TYPE CHAR) (OPTION_TYPE BOOL) isConstructor isconstructor_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> BOOL) isCharT ischart_v -/
theorem ischart_v_thm : Arrow TOKENS_TOKEN_TYPE BOOL isCharT ischart_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> BOOL) isAlphaSym isalphasym_v -/
theorem isalphasym_v_thm : Arrow TOKENS_TOKEN_TYPE BOOL isAlphaSym isalphasym_v := by replayed

/- HOL4: (OPTION_TYPE BOOL --> OPTION_TYPE a --> OPTION_TYPE a --> OPTION_TYPE a) ifM ifm_v -/
theorem ifm_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (OPTION_TYPE BOOL) (Arrow (OPTION_TYPE a) (Arrow (OPTION_TYPE a) (OPTION_TYPE a))) ifM ifm_v := by replayed

/- HOL4: (EXP_TYPE --> OPTION_TYPE PAT_TYPE) EtoPat etopat_v -/
theorem etopat_v_thm : Arrow EXP_TYPE (OPTION_TYPE PAT_TYPE) EtoPat etopat_v := by replayed

/- HOL4: (LIST_TYPE EXP_TYPE --> OPTION_TYPE EXP_TYPE) Eseq_encode eseq_encode_v -/
theorem eseq_encode_v_thm : Arrow (LIST_TYPE EXP_TYPE) (OPTION_TYPE EXP_TYPE) Eseq_encode eseq_encode_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> OPTION_TYPE NUM) destWordT destwordt_v -/
theorem destwordt_v_thm : Arrow TOKENS_TOKEN_TYPE (OPTION_TYPE NUM) destWordT destwordt_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE a b --> OPTION_TYPE STRING_TYPE) destTyvarPT desttyvarpt_v -/
theorem desttyvarpt_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE a b) (OPTION_TYPE STRING_TYPE) destTyvarPT desttyvarpt_v := by replayed

/- HOL4: (GRAMMAR_SYMBOL_TYPE a b --> OPTION_TYPE a) destTOK desttok_v -/
theorem desttok_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (GRAMMAR_SYMBOL_TYPE a b) (OPTION_TYPE a) destTOK desttok_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> OPTION_TYPE STRING_TYPE) destSymbolT destsymbolt_v -/
theorem destsymbolt_v_thm : Arrow TOKENS_TOKEN_TYPE (OPTION_TYPE STRING_TYPE) destSymbolT destsymbolt_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> OPTION_TYPE STRING_TYPE) destStringT deststringt_v -/
theorem deststringt_v_thm : Arrow TOKENS_TOKEN_TYPE (OPTION_TYPE STRING_TYPE) destStringT deststringt_v := by replayed

/- HOL4: (PEGEXEC_EVALCASE_TYPE c d b (LIST_TYPE CHAR) --> PEG_PEGRESULT_TYPE (LIST_TYPE a) b (LIST_TYPE CHAR)) destResult
    destresult_v -/
theorem destresult_v_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (c : γ → v → Prop) (d : δ → v → Prop) (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (PEGEXEC_EVALCASE_TYPE c d b (LIST_TYPE CHAR)) (PEG_PEGRESULT_TYPE (LIST_TYPE a) b (LIST_TYPE CHAR)) destResult
      destresult_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> OPTION_TYPE (PAIR_TYPE TOKENS_PATH_TYPE STRING_TYPE)) destLongidT destlongidt_v -/
theorem destlongidt_v_thm :
    Arrow TOKENS_TOKEN_TYPE (OPTION_TYPE (PAIR_TYPE TOKENS_PATH_TYPE STRING_TYPE)) destLongidT destlongidt_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE a b c --> OPTION_TYPE (GRAMMAR_SYMBOL_TYPE a b)) destLf destlf_v -/
theorem destlf_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE a b c) (OPTION_TYPE (GRAMMAR_SYMBOL_TYPE a b)) destLf destlf_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> OPTION_TYPE INT) destIntT destintt_v -/
theorem destintt_v_thm : Arrow TOKENS_TOKEN_TYPE (OPTION_TYPE INT) destIntT destintt_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> OPTION_TYPE STRING_TYPE) destFFIT destffit_v -/
theorem destffit_v_thm : Arrow TOKENS_TOKEN_TYPE (OPTION_TYPE STRING_TYPE) destFFIT destffit_v := by replayed

/- HOL4: (OP_TYPE --> OPTION_TYPE STRING_TYPE) destFFIop destffiop_v -/
theorem destffiop_v_thm : Arrow OP_TYPE (OPTION_TYPE STRING_TYPE) destFFIop destffiop_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> OPTION_TYPE CHAR) destCharT destchart_v -/
theorem destchart_v_thm : Arrow TOKENS_TOKEN_TYPE (OPTION_TYPE CHAR) destCharT destchart_v := by replayed

/- HOL4: (TOKENS_TOKEN_TYPE --> OPTION_TYPE STRING_TYPE) destAlphaT destalphat_v -/
theorem destalphat_v_thm : Arrow TOKENS_TOKEN_TYPE (OPTION_TYPE STRING_TYPE) destAlphaT destalphat_v := by replayed

/- HOL4: (EXP_TYPE --> (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE) --> LIST_TYPE EXP_TYPE --> a) --> a --> a) dest_Conk
    dest_conk_v -/
theorem dest_conk_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow EXP_TYPE
      (Arrow (Arrow (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) (Arrow (LIST_TYPE EXP_TYPE) a)) (Arrow a a)) dest_Conk
      dest_conk_v := by replayed

/- HOL4: (PAT_TYPE --> EXP_TYPE --> PAIR_TYPE STRING_TYPE EXP_TYPE) dePat depat_v -/
theorem depat_v_thm : Arrow PAT_TYPE (Arrow EXP_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) dePat depat_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE) -->
   PEG_PEGRESULT_TYPE (LIST_TYPE a)
     (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) (LIST_TYPE CHAR))
    cml_parse_nTopLevelDecs cml_parse_ntopleveldecs_v -/
theorem cml_parse_ntopleveldecs_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE))
      (PEG_PEGRESULT_TYPE (LIST_TYPE a)
        (LIST_TYPE (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) (LIST_TYPE CHAR))
      cml_parse_nTopLevelDecs cml_parse_ntopleveldecs_v := by replayed

/- HOL4: (LIST_TYPE (PEG_PEGSYM_TYPE a b (LIST_TYPE c) d) --> PEG_PEGSYM_TYPE a b (LIST_TYPE c) d) choicel choicel_v -/
theorem choicel_v_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) (d : δ → v → Prop) :
    Arrow (LIST_TYPE (PEG_PEGSYM_TYPE a b (LIST_TYPE c) d)) (PEG_PEGSYM_TYPE a b (LIST_TYPE c) d) choicel choicel_v := by replayed

/- HOL4: (GRAM_MMLNONT_TYPE --> LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) -->
   LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)) bindNT bindnt_v -/
theorem bindnt_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow GRAM_MMLNONT_TYPE
      (Arrow (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE))
        (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE)))
      bindNT bindnt_v := by replayed

/- HOL4: (GRAM_MMLNONT_TYPE --> LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) -->
   GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE) bindNT0 bindnt0_v -/
theorem bindnt0_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow GRAM_MMLNONT_TYPE
      (Arrow (LIST_TYPE (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE))
        (GRAMMAR_PARSETREE_TYPE a GRAM_MMLNONT_TYPE LOCATION_LOCS_TYPE))
      bindNT0 bindnt0_v := by replayed

/- HOL4: (EXP_TYPE --> LOCS_TYPE --> EXP_TYPE) bind_loc bind_loc_v -/
theorem bind_loc_v_thm : Arrow EXP_TYPE (Arrow LOCS_TYPE EXP_TYPE) bind_loc bind_loc_v := by replayed

end parserProg
