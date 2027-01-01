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
import CakeML.Compiler.Bootstrap.Translation.Proofs.ParserProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.HolBaseProgThms
import CakeML.Translator.CodeProofTac
/-! One theorem of `parserProg` proved directly from the code. HOL4's proof could not be replayed for it, because the translated definition of `ptree_Eliteral` is HOL4's own copy. -/
open Aux.CodeProof
code_rel mlstring.mlstring ml_translator.STRING_TYPE
code_rel List ml_translator.LIST_TYPE
code_rel Prod ml_translator.PAIR_TYPE
code_rel Sum std_prelude.SUM_TYPE
code_rel Option std_prelude.OPTION_TYPE
code_rel Nat ml_translator.NUM
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option warn.sorry false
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


macro "code_side" : tactic => `(tactic| all_goals first
  | infer_instance | exact ⟨[]⟩ | exact ⟨Classical.choice inferInstance⟩ | assumption | exact ⟨by assumption⟩ | exact ⟨default⟩ | trace_state)
/-- the values of type `MMLnonT` are constants with numbers of their own -/
theorem nont_rep (x : gram.MMLnonT) (u) (h : GRAM_MMLNONT_TYPE x u) : ∃ s, u = .Conv (some (.TypeStamp s 171 x.ctorIdx)) [] := by
  cases x <;> exact ⟨_, h⟩
theorem nont_fun (x : gram.MMLnonT) (u w) (h : GRAM_MMLNONT_TYPE x u) (g : GRAM_MMLNONT_TYPE x w) : u = w := by
  cases x <;> exact h.trans g.symm
theorem nont_inj (x y : gram.MMLnonT) (h : x.ctorIdx = y.ctorIdx) : x = y := by
  have H : ∀ x : gram.MMLnonT, gram.MMLnonT.ofNat x.ctorIdx = x := by intro x; cases x <;> rfl
  rw [← H x, h, H y]
theorem nont_eq : ml_translator.EqualityType GRAM_MMLNONT_TYPE := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u h; obtain ⟨s, rfl⟩ := nont_rep x u h; simp [ml_translator.no_closures]
  · rintro x u y w ⟨h, g⟩
    constructor
    · rintro rfl; obtain ⟨s, e⟩ := nont_rep x u h; obtain ⟨t, e'⟩ := nont_rep y u g; rw [e] at e'; injection e' with e' _; injection e' with e'; injection e' with _ _ e'
      exact nont_inj x y e'
    · rintro rfl; exact nont_fun x u w h g
  · rintro x u y w ⟨h, g⟩; obtain ⟨s, rfl⟩ := nont_rep x u h; obtain ⟨t, rfl⟩ := nont_rep y w g
    simp [ml_translator.types_match, ml_translator.types_match_list, semanticPrimitives.ctor_same_type, semanticPrimitives.same_type]
theorem sum_eq {α β : Type} {A : α → semanticPrimitives.v → Prop} {B : β → semanticPrimitives.v → Prop} (a : ml_translator.EqualityType A) (b : ml_translator.EqualityType B) :
    ml_translator.EqualityType (std_prelude.SUM_TYPE A B) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | x) u ⟨p, rfl, h⟩
    · simp [ml_translator.no_closures, a.1 x p h]
    · simp [ml_translator.no_closures, b.1 x p h]
  · rintro (x | x) u (y | y) w ⟨⟨p, rfl, h⟩, ⟨q, rfl, g⟩⟩
    · simp [a.2.1 x p y q ⟨h, g⟩]
    · simp
    · simp
    · simp [b.2.1 x p y q ⟨h, g⟩]
  · rintro (x | x) u (y | y) w ⟨⟨p, rfl, h⟩, ⟨q, rfl, g⟩⟩
    · simp [ml_translator.types_match, ml_translator.types_match_list, semanticPrimitives.ctor_same_type, semanticPrimitives.same_type, a.2.2 x p y q ⟨h, g⟩]
    · simp [ml_translator.types_match, ml_translator.types_match_list, semanticPrimitives.ctor_same_type, semanticPrimitives.same_type]
    · simp [ml_translator.types_match, ml_translator.types_match_list, semanticPrimitives.ctor_same_type, semanticPrimitives.same_type]
    · simp [ml_translator.types_match, ml_translator.types_match_list, semanticPrimitives.ctor_same_type, semanticPrimitives.same_type, b.2.2 x p y q ⟨h, g⟩]
/-- the function in the form of its code -/
theorem ptree_Eliteral_eq {γ : Type} [Inhabited γ] : (cmlPtreeConversion.ptree_Eliteral : grammar.parsetree tokens.token gram.MMLnonT γ → _) = fun t => match t with
    | .Lf _ => none
    | .Nd nt subs => if LENGTH subs = 1 ∧ nt.1 = Sum.inl gram.nEliteral then
        match tokenUtils.destLf (HD subs) with
        | none => none
        | some lf => match tokenUtils.destTOK lf with
          | none => none
          | some t => OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE
              (match tokenUtils.destIntT t with | none => none | some i => some (ast.Lit (ast.IntLit i)))
              (match tokenUtils.destCharT t with | none => none | some c => some (ast.Lit (ast.Char c))))
              (match tokenUtils.destStringT t with | none => none | some s => some (ast.Lit (ast.StrLit s))))
              (match tokenUtils.destWordT t with | none => none | some n => some (ast.Lit (ast.Word64 (n2w n)))))
              (match tokenUtils.destFFIT t with | none => none | some s => some (ast.App (ast.FFI s) []))
      else none := by
  funext t
  cases t with
  | Lf => rfl
  | Nd nt subs =>
    simp only [cmlPtreeConversion.ptree_Eliteral, OPTION_IGNORE_BIND, OPTION_GUARD, gram.mkNT]
    split <;> simp only [OPTION_BIND]
    · cases tokenUtils.destLf (HD subs) with
      | none => rfl
      | some lf => cases h : tokenUtils.destTOK lf with
        | none => simp only [h]
        | some t => simp only [h]; cases tokenUtils.destIntT t <;> cases tokenUtils.destCharT t <;> cases tokenUtils.destStringT t <;> cases tokenUtils.destWordT t <;> cases tokenUtils.destFFIT t <;> rfl
/- HOL4: (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a --> OPTION_TYPE EXP_TYPE) ptree_Eliteral ptree_eliteral_v
Lean's `ptree_Eliteral` asks that the type of locations has an element, because it uses `HD`. -/
theorem ptree_eliteral_v_thm {α : Type} [Inhabited α] (a : α → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE TOKENS_TOKEN_TYPE GRAM_MMLNONT_TYPE a) (OPTION_TYPE EXP_TYPE) ptree_Eliteral ptree_eliteral_v := by
  rw [ptree_Eliteral_eq]; code_proof
  all_goals first
    | exact ⟨default⟩
    | exact sum_eq nont_eq (ml_translator.EqualityType_NUM_BOOL (α := Fin 8) (β := Fin 8)).1
    | (rintro ⟨h, _⟩ rfl; simp [LENGTH] at h)
    | infer_instance

end parserProg
