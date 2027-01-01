import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Parsing.LexerImpl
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
import CakeML.Prelude.PatternMatches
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
import CakeML.Semantics.LexerFun
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Tokens
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.LexerProg
import CakeML.Replay.LexerProofs4
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace lexerProg
open HOL
open from_wordProg (LOCATION_LOCS_TYPE)
open hol_baseProg (LOCATION_LOCN_TYPE)
open lexer_fun (get_token init_loc isAlphaNumPrime isSymbol is_single_char_symbol lexer_fun lexer_fun_aux mkCharS next_line next_loc next_token read_FFIcall read_Ident read_Ident_ret read_char_as_3digits read_string read_while skip_comment symbol to_path token_of_sym)
open lexer_impl (next_sym_alt)
open location (locn locs)
open ml_translator (Arrow BOOL CHAR LIST_TYPE NUM PAIR_TYPE STRING_TYPE)
open mlstring (mlstring)
open semanticPrimitives (v)
open std_prelude (OPTION_TYPE)
open tokens (path token)

/- HOL4: (LEXER_FUN_SYMBOL_TYPE --> TOKENS_TOKEN_TYPE) token_of_sym token_of_sym_v -/
theorem token_of_sym_v_thm : Arrow LEXER_FUN_SYMBOL_TYPE TOKENS_TOKEN_TYPE token_of_sym token_of_sym_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> TOKENS_PATH_TYPE) to_path to_path_v -/
theorem to_path_v_thm : Arrow (LIST_TYPE STRING_TYPE) TOKENS_PATH_TYPE to_path to_path_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> NUM --> LOCATION_LOCN_TYPE --> OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) LOCATION_LOCN_TYPE))
    skip_comment skip_comment_v -/
theorem skip_comment_v_thm :
    Arrow (LIST_TYPE CHAR)
      (Arrow NUM (Arrow LOCATION_LOCN_TYPE (OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) LOCATION_LOCN_TYPE)))) skip_comment
      skip_comment_v := by replayed

/- HOL4: ((CHAR --> BOOL) --> LIST_TYPE CHAR --> LIST_TYPE CHAR --> PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR)) read_while
    read_while_v -/
theorem read_while_v_thm :
    Arrow (Arrow CHAR BOOL)
      (Arrow (LIST_TYPE CHAR) (Arrow (LIST_TYPE CHAR) (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR)))) read_while
      read_while_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> LIST_TYPE CHAR --> LOCATION_LOCN_TYPE -->
   PAIR_TYPE LEXER_FUN_SYMBOL_TYPE (PAIR_TYPE LOCATION_LOCN_TYPE (LIST_TYPE CHAR))) read_string read_string_v -/
theorem read_string_v_thm :
    Arrow (LIST_TYPE CHAR)
      (Arrow (LIST_TYPE CHAR)
        (Arrow LOCATION_LOCN_TYPE (PAIR_TYPE LEXER_FUN_SYMBOL_TYPE (PAIR_TYPE LOCATION_LOCN_TYPE (LIST_TYPE CHAR)))))
      read_string read_string_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> LOCATION_LOCN_TYPE --> LIST_TYPE (LIST_TYPE CHAR) -->
   PAIR_TYPE LEXER_FUN_SYMBOL_TYPE (PAIR_TYPE LOCATION_LOCN_TYPE (LIST_TYPE CHAR))) read_Ident read_ident_v -/
theorem read_ident_v_thm :
    Arrow (LIST_TYPE CHAR)
      (Arrow LOCATION_LOCN_TYPE
        (Arrow (LIST_TYPE (LIST_TYPE CHAR))
          (PAIR_TYPE LEXER_FUN_SYMBOL_TYPE (PAIR_TYPE LOCATION_LOCN_TYPE (LIST_TYPE CHAR)))))
      read_Ident read_ident_v := by replayed

/- HOL4: (LIST_TYPE (LIST_TYPE CHAR) --> LIST_TYPE CHAR --> a --> b --> PAIR_TYPE LEXER_FUN_SYMBOL_TYPE (PAIR_TYPE a b))
    read_Ident_ret read_ident_ret_v -/
theorem read_ident_ret_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (LIST_TYPE CHAR))
      (Arrow (LIST_TYPE CHAR) (Arrow a (Arrow b (PAIR_TYPE LEXER_FUN_SYMBOL_TYPE (PAIR_TYPE a b))))) read_Ident_ret
      read_ident_ret_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> LIST_TYPE CHAR --> LOCATION_LOCN_TYPE -->
   PAIR_TYPE LEXER_FUN_SYMBOL_TYPE (PAIR_TYPE LOCATION_LOCN_TYPE (LIST_TYPE CHAR))) read_FFIcall read_fficall_v -/
theorem read_fficall_v_thm :
    Arrow (LIST_TYPE CHAR)
      (Arrow (LIST_TYPE CHAR)
        (Arrow LOCATION_LOCN_TYPE (PAIR_TYPE LEXER_FUN_SYMBOL_TYPE (PAIR_TYPE LOCATION_LOCN_TYPE (LIST_TYPE CHAR)))))
      read_FFIcall read_fficall_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> OPTION_TYPE (PAIR_TYPE CHAR (LIST_TYPE CHAR))) read_char_as_3digits read_char_as_3digits_v -/
theorem read_char_as_3digits_v_thm :
    Arrow (LIST_TYPE CHAR) (OPTION_TYPE (PAIR_TYPE CHAR (LIST_TYPE CHAR))) read_char_as_3digits read_char_as_3digits_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> LOCATION_LOCN_TYPE -->
   OPTION_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE (LIST_TYPE CHAR)))) next_token next_token_v -/
theorem next_token_v_thm :
    Arrow (LIST_TYPE CHAR)
      (Arrow LOCATION_LOCN_TYPE
        (OPTION_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE (LIST_TYPE CHAR)))))
      next_token next_token_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> LOCATION_LOCN_TYPE -->
   OPTION_TYPE (PAIR_TYPE LEXER_FUN_SYMBOL_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE (LIST_TYPE CHAR)))) next_sym_alt
    next_sym_alt_v -/
theorem next_sym_alt_v_thm :
    Arrow (LIST_TYPE CHAR)
      (Arrow LOCATION_LOCN_TYPE
        (OPTION_TYPE (PAIR_TYPE LEXER_FUN_SYMBOL_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE (LIST_TYPE CHAR)))))
      next_sym_alt next_sym_alt_v := by replayed

/- HOL4: (NUM --> LOCATION_LOCN_TYPE --> LOCATION_LOCN_TYPE) next_loc next_loc_v -/
theorem next_loc_v_thm : Arrow NUM (Arrow LOCATION_LOCN_TYPE LOCATION_LOCN_TYPE) next_loc next_loc_v := by replayed

/- HOL4: (LOCATION_LOCN_TYPE --> LOCATION_LOCN_TYPE) next_line next_line_v -/
theorem next_line_v_thm : Arrow LOCATION_LOCN_TYPE LOCATION_LOCN_TYPE next_line next_line_v := by replayed

/- HOL4: (LEXER_FUN_SYMBOL_TYPE --> LEXER_FUN_SYMBOL_TYPE) mkCharS mkchars_v -/
theorem mkchars_v_thm : Arrow LEXER_FUN_SYMBOL_TYPE LEXER_FUN_SYMBOL_TYPE mkCharS mkchars_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) lexer_fun lexer_fun_v -/
theorem lexer_fun_v_thm :
    Arrow (LIST_TYPE CHAR) (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) lexer_fun lexer_fun_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> LOCATION_LOCN_TYPE --> LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)) lexer_fun_aux
    lexer_fun_aux_v -/
theorem lexer_fun_aux_v_thm :
    Arrow (LIST_TYPE CHAR) (Arrow LOCATION_LOCN_TYPE (LIST_TYPE (PAIR_TYPE TOKENS_TOKEN_TYPE LOCATION_LOCS_TYPE)))
      lexer_fun_aux lexer_fun_aux_v := by replayed

/- HOL4: (CHAR --> BOOL) isSymbol issymbol_v -/
theorem issymbol_v_thm : Arrow CHAR BOOL isSymbol issymbol_v := by replayed

/- HOL4: (CHAR --> BOOL) isAlphaNumPrime isalphanumprime_v -/
theorem isalphanumprime_v_thm : Arrow CHAR BOOL isAlphaNumPrime isalphanumprime_v := by replayed

/- HOL4: (CHAR --> BOOL) is_single_char_symbol is_single_char_symbol_v -/
theorem is_single_char_symbol_v_thm : Arrow CHAR BOOL is_single_char_symbol is_single_char_symbol_v := by replayed

/- HOL4: LOCATION_LOCN_TYPE init_loc init_loc_v -/
theorem init_loc_v_thm : LOCATION_LOCN_TYPE init_loc init_loc_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> LIST_TYPE CHAR) IMPLODE implode_1_v -/
theorem implode_1_v_thm : Arrow (LIST_TYPE CHAR) (LIST_TYPE CHAR) IMPLODE implode_1_v := by replayed

/- HOL4: (LIST_TYPE CHAR --> TOKENS_TOKEN_TYPE) get_token get_token_v -/
theorem get_token_v_thm : Arrow (LIST_TYPE CHAR) TOKENS_TOKEN_TYPE get_token get_token_v := by replayed

end lexerProg
