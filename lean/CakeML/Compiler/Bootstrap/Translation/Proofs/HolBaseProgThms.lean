import CakeML.Basis.ListProgSaved
import CakeML.Basis.MapProg
import CakeML.Basis.MapProgSaved
import CakeML.Basis.Pure.Mlint
import CakeML.Basis.Pure.Mlstring
import CakeML.CvTranslator.BitsBitwise
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Misc.Misc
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
import CakeML.Prelude.ErrorMonad
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Gcd
import CakeML.Prelude.Grammar
import CakeML.Prelude.Ieee
import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.IndexedListRelations
import CakeML.Prelude.InitialAlgebra
import CakeML.Prelude.Int
import CakeML.Prelude.IntBitwise
import CakeML.Prelude.LazyAppend
import CakeML.Prelude.List
import CakeML.Prelude.Llist
import CakeML.Prelude.LlistExtra
import CakeML.Prelude.Location
import CakeML.Prelude.LogicalOverloads
import CakeML.Prelude.M16Library
import CakeML.Prelude.M18Library
import CakeML.Prelude.Multiword
import CakeML.Prelude.Numerals
import CakeML.Prelude.ParserSizes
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
import CakeML.Prelude.WordLangSizes
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.HolBaseProg
import CakeML.Replay.HolBaseProofs15
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace hol_baseProg
open HOL
open MapProg (FMAP_TYPE MAP_TYPE)
open errorMonad (error)
open grammar (parsetree ptree_head symbol)
open int_bitwise (bits_of_int bits_of_num int_and int_bitwise int_not int_of_bits int_or int_xor num_of_bits)
open location (locn locnle)
open misc (anub lookup_any make_even the)
open ml_translator (Arrow BOOL EqualityType INT LIST_TYPE NUM PAIR_TYPE PRECONDITION STRING_TYPE UNIT_TYPE WORD)
open mlint (int_cmp)
open mlstring (fast_compare mlstring)
open semanticPrimitives (v)
open sptree (difference fromAList insert inter_eq list_to_num_set lookup mk_BN mk_BS spt_center spt_left spt_right subspt)
open std_prelude (OPTION_TYPE SUM_TYPE)

/- HOL4: (NUM --> LIST_TYPE BOOL --> LIST_TYPE BOOL) zero_extend zero_extend_v -/
theorem zero_extend_v_thm : Arrow NUM (Arrow (LIST_TYPE BOOL) (LIST_TYPE BOOL)) zero_extend zero_extend_v := by replayed

/- HOL4: (LIST_TYPE BOOL --> NUM) v2n v2n_v -/
theorem v2n_v_thm : Arrow (LIST_TYPE BOOL) NUM v2n v2n_v := by replayed

/- HOL4: (SUM_TYPE a b --> BOOL) ISR sum_isr_v -/
theorem sum_isr_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (SUM_TYPE a b) BOOL ISR sum_isr_v := by replayed

/- HOL4: (SUM_TYPE a b --> BOOL) ISL sum_isl_v -/
theorem sum_isl_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (SUM_TYPE a b) BOOL ISL sum_isl_v := by replayed

/- HOL4:  [.] (SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a --> BOOL) subspt sptree_subspt_v -/
theorem sptree_subspt_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a → Arrow (SPTREE_SPT_TYPE a) (Arrow (SPTREE_SPT_TYPE a) BOOL) subspt sptree_subspt_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a) spt_right sptree_spt_right_v -/
theorem sptree_spt_right_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE a) (SPTREE_SPT_TYPE a) spt_right sptree_spt_right_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a) spt_left sptree_spt_left_v -/
theorem sptree_spt_left_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE a) (SPTREE_SPT_TYPE a) spt_left sptree_spt_left_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE a --> OPTION_TYPE a) spt_center sptree_spt_center_v -/
theorem sptree_spt_center_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE a) (OPTION_TYPE a) spt_center sptree_spt_center_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE a --> a --> SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a) mk_BS sptree_mk_bs_v -/
theorem sptree_mk_bs_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE a) (Arrow a (Arrow (SPTREE_SPT_TYPE a) (SPTREE_SPT_TYPE a))) mk_BS sptree_mk_bs_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a) mk_BN sptree_mk_bn_v -/
theorem sptree_mk_bn_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (SPTREE_SPT_TYPE a) (Arrow (SPTREE_SPT_TYPE a) (SPTREE_SPT_TYPE a)) mk_BN sptree_mk_bn_v := by replayed

/- HOL4: ((b --> a) --> SPTREE_SPT_TYPE b --> SPTREE_SPT_TYPE a) map sptree_map_v -/
theorem sptree_map_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (Arrow b a) (Arrow (SPTREE_SPT_TYPE b) (SPTREE_SPT_TYPE a)) sptree.map sptree_map_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE a --> OPTION_TYPE a) lookup sptree_lookup_v -/
theorem sptree_lookup_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (SPTREE_SPT_TYPE a) (OPTION_TYPE a)) lookup sptree_lookup_v := by replayed

/- HOL4: (LIST_TYPE NUM --> SPTREE_SPT_TYPE UNIT_TYPE) list_to_num_set sptree_list_to_num_set_v -/
theorem sptree_list_to_num_set_v_thm :
    Arrow (LIST_TYPE NUM) (SPTREE_SPT_TYPE UNIT_TYPE) list_to_num_set sptree_list_to_num_set_v := by replayed

/- HOL4:  [.] (SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a) inter_eq sptree_inter_eq_v -/
theorem sptree_inter_eq_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a → Arrow (SPTREE_SPT_TYPE a) (Arrow (SPTREE_SPT_TYPE a) (SPTREE_SPT_TYPE a)) inter_eq sptree_inter_eq_v := by replayed

/- HOL4: (NUM --> UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) insert sptree_insert_v -/
theorem sptree_insert_v_thm :
    Arrow NUM (Arrow UNIT_TYPE (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE))) sptree.insert
      sptree_insert_v := by replayed

/- HOL4: (NUM --> a --> SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a) insert sptree_insert_1_v -/
theorem sptree_insert_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow a (Arrow (SPTREE_SPT_TYPE a) (SPTREE_SPT_TYPE a))) sptree.insert sptree_insert_1_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM a) --> SPTREE_SPT_TYPE a) fromAList sptree_fromalist_v -/
theorem sptree_fromalist_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE NUM a)) (SPTREE_SPT_TYPE a) fromAList sptree_fromalist_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE b --> SPTREE_SPT_TYPE a) difference sptree_difference_v -/
theorem sptree_difference_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (SPTREE_SPT_TYPE a) (Arrow (SPTREE_SPT_TYPE b) (SPTREE_SPT_TYPE a)) difference sptree_difference_v := by replayed

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) PARTITION sorting_partition_v -/
theorem sorting_partition_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a))) PARTITION sorting_partition_v := by replayed

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) PART
    sorting_part_v -/
theorem sorting_part_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a BOOL)
      (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a))))) PART
      sorting_part_v := by replayed

/- HOL4: (LIST_TYPE BOOL --> NUM --> LIST_TYPE BOOL) shiftr shiftr_v -/
theorem shiftr_v_thm : Arrow (LIST_TYPE BOOL) (Arrow NUM (LIST_TYPE BOOL)) shiftr shiftr_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM) COUNT_LIST rich_list_count_list_v -/
theorem rich_list_count_list_v_thm : Arrow NUM (LIST_TYPE NUM) COUNT_LIST rich_list_count_list_v := by replayed

/- HOL4:  [.] ((a --> a --> BOOL) --> (b --> b --> BOOL) --> PAIR_TYPE a b --> PAIR_TYPE a b --> BOOL) $LEX pair_lex_v -/
theorem pair_lex_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    EqualityType a →
      Arrow (Arrow a (Arrow a BOOL)) (Arrow (Arrow b (Arrow b BOOL)) (Arrow (PAIR_TYPE a b) (Arrow (PAIR_TYPE a b) BOOL)))
        LEX pair_lex_v := by replayed

/- HOL4: ((a --> c) --> (b --> d) --> PAIR_TYPE a b --> PAIR_TYPE c d) $## pair__v -/
theorem pair__v_thm {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (a : α → v → Prop) (c : γ → v → Prop) (b : β → v → Prop) (d : δ → v → Prop) :
    Arrow (Arrow a c) (Arrow (Arrow b d) (Arrow (PAIR_TYPE a b) (PAIR_TYPE c d))) PAIR_MAP pair__v := by replayed

/- HOL4: (OPTION_TYPE a --> (a --> OPTION_TYPE (LIST_TYPE a)) --> OPTION_TYPE (LIST_TYPE a)) monad_bind option_option_bind_v -/
theorem option_option_bind_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (OPTION_TYPE a) (Arrow (Arrow a (OPTION_TYPE (LIST_TYPE a))) (OPTION_TYPE (LIST_TYPE a))) OPTION_BIND
      option_option_bind_v := by replayed

/- HOL4: (OPTION_TYPE b --> (b --> OPTION_TYPE a) --> OPTION_TYPE a) monad_bind option_option_bind_2_v -/
theorem option_option_bind_2_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (OPTION_TYPE b) (Arrow (Arrow b (OPTION_TYPE a)) (OPTION_TYPE a)) OPTION_BIND option_option_bind_2_v := by replayed

/- HOL4: (OPTION_TYPE (LIST_TYPE a) --> (LIST_TYPE a --> OPTION_TYPE (LIST_TYPE a)) --> OPTION_TYPE (LIST_TYPE a)) monad_bind
    option_option_bind_1_v -/
theorem option_option_bind_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (OPTION_TYPE (LIST_TYPE a))
      (Arrow (Arrow (LIST_TYPE a) (OPTION_TYPE (LIST_TYPE a))) (OPTION_TYPE (LIST_TYPE a))) OPTION_BIND
      option_option_bind_1_v := by replayed

/- HOL4: (OPTION_TYPE a --> BOOL) IS_NONE option_is_none_v -/
theorem option_is_none_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (OPTION_TYPE a) BOOL IS_NONE option_is_none_v := by replayed

/- HOL4: (NUM --> LIST_TYPE WORD) n2mw multiword_n2mw_v -/
theorem multiword_n2mw_v_thm :
    Arrow NUM (LIST_TYPE WORD : List (word (Fin 32)) → v → Prop) n2mw multiword_n2mw_v := by replayed

/- HOL4: (NUM --> LIST_TYPE WORD) n2mw multiword_n2mw_1_v -/
theorem multiword_n2mw_1_v_thm :
    Arrow NUM (LIST_TYPE WORD : List (word (Fin 64)) → v → Prop) n2mw multiword_n2mw_1_v := by replayed

/- HOL4: (INT --> PAIR_TYPE BOOL (LIST_TYPE WORD)) i2mw multiword_i2mw_v -/
theorem multiword_i2mw_v_thm :
    Arrow INT (PAIR_TYPE BOOL (LIST_TYPE WORD) : Prop × List (word (Fin 32)) → v → Prop) i2mw multiword_i2mw_v := by replayed

/- HOL4: (INT --> PAIR_TYPE BOOL (LIST_TYPE WORD)) i2mw multiword_i2mw_1_v -/
theorem multiword_i2mw_1_v_thm :
    Arrow INT (PAIR_TYPE BOOL (LIST_TYPE WORD) : Prop × List (word (Fin 64)) → v → Prop) i2mw multiword_i2mw_1_v := by replayed

/- HOL4: (a --> OPTION_TYPE a --> a) the misc_the_v -/
theorem misc_the_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a (Arrow (OPTION_TYPE a) a) the misc_the_v := by replayed

/- HOL4: (NUM --> NUM) make_even misc_make_even_v -/
theorem misc_make_even_v_thm : Arrow NUM NUM make_even misc_make_even_v := by replayed

/- HOL4: (NUM --> SPTREE_SPT_TYPE a --> a --> a) lookup_any misc_lookup_any_v -/
theorem misc_lookup_any_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (SPTREE_SPT_TYPE a) (Arrow a a)) lookup_any misc_lookup_any_v := by replayed

/- HOL4: EqualityType a ⇒ (LIST_TYPE (PAIR_TYPE a b) --> LIST_TYPE a --> LIST_TYPE (PAIR_TYPE a b)) anub misc_anub_v -/
theorem misc_anub_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    EqualityType a → Arrow (LIST_TYPE (PAIR_TYPE a b)) (Arrow (LIST_TYPE a) (LIST_TYPE (PAIR_TYPE a b))) anub misc_anub_v := by replayed

/- HOL4: (LOCATION_LOCN_TYPE --> LOCATION_LOCN_TYPE --> BOOL) locnle location_locnle_v -/
theorem location_locnle_v_thm :
    Arrow LOCATION_LOCN_TYPE (Arrow LOCATION_LOCN_TYPE BOOL) location.locnle location_locnle_v := by replayed

/- HOL4: (NUM --> LIST_TYPE a --> LIST_TYPE a) TAKE list_take_v -/
theorem list_take_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a)) TAKE list_take_v := by replayed

/- HOL4: (LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) REV list_rev_v -/
theorem list_rev_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) REV list_rev_v := by replayed

/- HOL4: ((b --> OPTION_TYPE a) --> LIST_TYPE b --> OPTION_TYPE (LIST_TYPE a)) OPT_MMAP list_opt_mmap_v -/
theorem list_opt_mmap_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (Arrow b (OPTION_TYPE a)) (Arrow (LIST_TYPE b) (OPTION_TYPE (LIST_TYPE a))) OPT_MMAP list_opt_mmap_v := by replayed

/- HOL4: EqualityType a ⇒ (LIST_TYPE a --> a --> BOOL) set list_list_to_set_v -/
theorem list_list_to_set_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a → Arrow (LIST_TYPE a) (Arrow a BOOL) LIST_TO_SET list_list_to_set_v := by replayed

/- HOL4: PRECONDITION (v2 < LENGTH v1) ⇒ (Eq NUM v2 --> Eq (LIST_TYPE a) v1 --> a) EL list_el_v -/
theorem list_el_v_thm {α : Type} [Nonempty α] (v2 : Nat) (v1 : List α) (a : α → v → Prop) :
    PRECONDITION (v2 < LENGTH v1) →
      Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq (LIST_TYPE a) v1) a) EL list_el_v := by replayed

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a) dropWhile list_dropwhile_v -/
theorem list_dropwhile_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (LIST_TYPE a)) dropWhile list_dropwhile_v := by replayed

/- HOL4: (NUM --> LIST_TYPE a --> LIST_TYPE a) DROP list_drop_v -/
theorem list_drop_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a)) DROP list_drop_v := by replayed

/- HOL4: (LIST_TYPE l --> LIST_TYPE l --> LIST_TYPE l) $++ list_append_v -/
theorem list_append_v_thm {ι : Type} [Nonempty ι] (l : ι → v → Prop) :
    Arrow (LIST_TYPE l) (Arrow (LIST_TYPE l) (LIST_TYPE l)) APPEND list_append_v := by replayed

/- HOL4:  [.] (Eq NUM v3 --> Eq (LIST_TYPE NUM) v4 --> NUM) l2n l2n_v -/
theorem l2n_v_thm (v3 : Nat) (v4 : List Nat) :
    PRECONDITION (l2n_side v3 v4) →
      Arrow (ml_translator.Eq NUM v3) (Arrow (ml_translator.Eq (LIST_TYPE NUM) v4) NUM) l2n l2n_v := by replayed

/- HOL4: (WORD --> INT) w2i integer_word_w2i_v -/
theorem integer_word_w2i_v_thm : Arrow (WORD : word (Fin 32) → v → Prop) INT w2i integer_word_w2i_v := by replayed

/- HOL4: (WORD --> INT) w2i integer_word_w2i_1_v -/
theorem integer_word_w2i_1_v_thm : Arrow (WORD : word (Fin 64) → v → Prop) INT w2i integer_word_w2i_1_v := by replayed

/- HOL4: (LIST_TYPE BOOL --> NUM) num_of_bits int_bitwise_num_of_bits_v -/
theorem int_bitwise_num_of_bits_v_thm : Arrow (LIST_TYPE BOOL) NUM num_of_bits int_bitwise_num_of_bits_v := by replayed

/- HOL4: (INT --> INT --> INT) int_xor int_bitwise_int_xor_v -/
theorem int_bitwise_int_xor_v_thm : Arrow INT (Arrow INT INT) int_xor int_bitwise_int_xor_v := by replayed

/- HOL4: (INT --> INT --> INT) int_or int_bitwise_int_or_v -/
theorem int_bitwise_int_or_v_thm : Arrow INT (Arrow INT INT) int_or int_bitwise_int_or_v := by replayed

/- HOL4: (PAIR_TYPE (LIST_TYPE BOOL) BOOL --> INT) int_of_bits int_bitwise_int_of_bits_v -/
theorem int_bitwise_int_of_bits_v_thm :
    Arrow (PAIR_TYPE (LIST_TYPE BOOL) BOOL) INT int_of_bits int_bitwise_int_of_bits_v := by replayed

/- HOL4: (INT --> INT) int_not int_bitwise_int_not_v -/
theorem int_bitwise_int_not_v_thm : Arrow INT INT int_not int_bitwise_int_not_v := by replayed

/- HOL4: ((BOOL --> BOOL --> BOOL) --> INT --> INT --> INT) int_bitwise int_bitwise_int_bitwise_v -/
theorem int_bitwise_int_bitwise_v_thm :
    Arrow (Arrow BOOL (Arrow BOOL BOOL)) (Arrow INT (Arrow INT INT)) int_bitwise int_bitwise_int_bitwise_v := by replayed

/- HOL4: (INT --> INT --> INT) int_and int_bitwise_int_and_v -/
theorem int_bitwise_int_and_v_thm : Arrow INT (Arrow INT INT) int_and int_bitwise_int_and_v := by replayed

/- HOL4: (NUM --> LIST_TYPE BOOL) bits_of_num int_bitwise_bits_of_num_v -/
theorem int_bitwise_bits_of_num_v_thm : Arrow NUM (LIST_TYPE BOOL) bits_of_num int_bitwise_bits_of_num_v := by replayed

/- HOL4: (INT --> PAIR_TYPE (LIST_TYPE BOOL) BOOL) bits_of_int int_bitwise_bits_of_int_v -/
theorem int_bitwise_bits_of_int_v_thm :
    Arrow INT (PAIR_TYPE (LIST_TYPE BOOL) BOOL) bits_of_int int_bitwise_bits_of_int_v := by replayed

/- HOL4: (GRAMMAR_PARSETREE_TYPE a b c --> GRAMMAR_SYMBOL_TYPE a b) ptree_head grammar_ptree_head_v -/
theorem grammar_ptree_head_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (GRAMMAR_PARSETREE_TYPE a b c) (GRAMMAR_SYMBOL_TYPE a b) ptree_head grammar_ptree_head_v := by replayed

/- HOL4: (FMAP_TYPE fast_compare STRING_TYPE b --> PAIR_TYPE STRING_TYPE b --> FMAP_TYPE fast_compare STRING_TYPE b) $|+
    fupdate_v -/
theorem fupdate_v_thm {β : Type} [Nonempty β] (b : β → v → Prop) :
    Arrow (FMAP_TYPE fast_compare STRING_TYPE b) (Arrow (PAIR_TYPE STRING_TYPE b) (FMAP_TYPE fast_compare STRING_TYPE b))
      FUPDATE fupdate_v := by replayed

/- HOL4: (FMAP_TYPE num_cmp NUM b --> PAIR_TYPE NUM b --> FMAP_TYPE num_cmp NUM b) $|+ fupdate_2_v -/
theorem fupdate_2_v_thm {β : Type} [Nonempty β] (b : β → v → Prop) :
    Arrow (FMAP_TYPE num_compare NUM b) (Arrow (PAIR_TYPE NUM b) (FMAP_TYPE num_compare NUM b)) FUPDATE fupdate_2_v := by replayed

/- HOL4: (FMAP_TYPE int_cmp INT b --> PAIR_TYPE INT b --> FMAP_TYPE int_cmp INT b) $|+ fupdate_1_v -/
theorem fupdate_1_v_thm {β : Type} [Nonempty β] (b : β → v → Prop) :
    Arrow (FMAP_TYPE int_cmp INT b) (Arrow (PAIR_TYPE INT b) (FMAP_TYPE int_cmp INT b)) FUPDATE fupdate_1_v := by replayed

/- HOL4: (NUM --> LIST_TYPE BOOL --> LIST_TYPE BOOL) fixwidth fixwidth_v -/
theorem fixwidth_v_thm : Arrow NUM (Arrow (LIST_TYPE BOOL) (LIST_TYPE BOOL)) fixwidth fixwidth_v := by replayed

/- HOL4: (FMAP_TYPE fast_compare STRING_TYPE b --> LIST_TYPE (PAIR_TYPE STRING_TYPE b) --> FMAP_TYPE fast_compare STRING_TYPE b)
    $|++ finite_map_fupdate_list_v -/
theorem finite_map_fupdate_list_v_thm {β : Type} [Nonempty β] (b : β → v → Prop) :
    Arrow (FMAP_TYPE fast_compare STRING_TYPE b)
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE b)) (FMAP_TYPE fast_compare STRING_TYPE b)) FUPDATE_LIST
      finite_map_fupdate_list_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE BOOL --> LIST_TYPE BOOL) field field_v -/
theorem field_v_thm : Arrow NUM (Arrow NUM (Arrow (LIST_TYPE BOOL) (LIST_TYPE BOOL))) field field_v := by replayed

/- HOL4: MAP_TYPE STRING_TYPE b fempty fempty_v -/
theorem fempty_v_thm {β : Type} [Nonempty β] (b : β → v → Prop) : MAP_TYPE STRING_TYPE b fempty fempty_v := by replayed

/- HOL4: MAP_TYPE NUM b fempty_1 fempty_1_v -/
theorem fempty_1_v_thm {β : Type} [Nonempty β] (b : β → v → Prop) : MAP_TYPE NUM b fempty_1 fempty_1_v := by replayed

/- HOL4: MAP_TYPE INT b fempty_0 fempty_0_v -/
theorem fempty_0_v_thm {β : Type} [Nonempty β] (b : β → v → Prop) : MAP_TYPE INT b fempty_0 fempty_0_v := by replayed

/- HOL4: (WORD --> WORD8 --> WORD --> BOOL --> WORD) set_byte byte_set_byte_v -/
theorem byte_set_byte_v_thm :
    Arrow (WORD : word (Fin 32) → v → Prop)
      (Arrow WORD (Arrow WORD (Arrow BOOL WORD)) : (word (Fin 8) → word (Fin 32) → Prop → word (Fin 32)) → v → Prop)
      set_byte byte_set_byte_v := by replayed

/- HOL4: (WORD --> WORD8 --> WORD --> BOOL --> WORD) set_byte byte_set_byte_1_v -/
theorem byte_set_byte_1_v_thm :
    Arrow (WORD : word (Fin 64) → v → Prop)
      (Arrow WORD (Arrow WORD (Arrow BOOL WORD)) : (word (Fin 8) → word (Fin 64) → Prop → word (Fin 64)) → v → Prop)
      set_byte byte_set_byte_1_v := by replayed

/- HOL4: (NUM --> WORD --> LIST_TYPE WORD8 --> WORD --> BOOL --> WORD) bytes_to_word byte_bytes_to_word_v -/
theorem byte_bytes_to_word_v_thm :
    Arrow NUM
      (Arrow WORD (Arrow (LIST_TYPE WORD) (Arrow WORD (Arrow BOOL WORD))) :
        (word (Fin 32) → List (word (Fin 8)) → word (Fin 32) → Prop → word (Fin 32)) → v → Prop)
      bytes_to_word byte_bytes_to_word_v := by replayed

/- HOL4: (NUM --> WORD --> LIST_TYPE WORD8 --> WORD --> BOOL --> WORD) bytes_to_word byte_bytes_to_word_1_v -/
theorem byte_bytes_to_word_1_v_thm :
    Arrow NUM
      (Arrow WORD (Arrow (LIST_TYPE WORD) (Arrow WORD (Arrow BOOL WORD))) :
        (word (Fin 64) → List (word (Fin 8)) → word (Fin 64) → Prop → word (Fin 64)) → v → Prop)
      bytes_to_word byte_bytes_to_word_1_v := by replayed

/- HOL4: (WORD --> BOOL --> NUM) byte_index byte_byte_index_v -/
theorem byte_byte_index_v_thm :
    Arrow (WORD : word (Fin 32) → v → Prop) (Arrow BOOL NUM) byte_index byte_byte_index_v := by replayed

/- HOL4: (WORD --> BOOL --> NUM) byte_index byte_byte_index_1_v -/
theorem byte_byte_index_1_v_thm :
    Arrow (WORD : word (Fin 64) → v → Prop) (Arrow BOOL NUM) byte_index byte_byte_index_1_v := by replayed

/- HOL4: (a --> (a --> BOOL) --> BOOL) $IN bool_in_v -/
theorem bool_in_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a (Arrow (Arrow a BOOL) BOOL) IN bool_in_v := by replayed

/- HOL4: (LIST_TYPE NUM --> LIST_TYPE BOOL --> LIST_TYPE NUM) bitify bitify_v -/
theorem bitify_v_thm : Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE BOOL) (LIST_TYPE NUM)) bitify bitify_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE b) --> FMAP_TYPE fast_compare STRING_TYPE b) alist_to_fmap alist_to_fmap_v -/
theorem alist_to_fmap_v_thm {β : Type} [Nonempty β] (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE b)) (FMAP_TYPE fast_compare STRING_TYPE b) alist_to_fmap alist_to_fmap_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM b) --> FMAP_TYPE num_cmp NUM b) alist_to_fmap alist_to_fmap_2_v -/
theorem alist_to_fmap_2_v_thm {β : Type} [Nonempty β] (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE NUM b)) (FMAP_TYPE num_compare NUM b) alist_to_fmap alist_to_fmap_2_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE INT b) --> FMAP_TYPE int_cmp INT b) alist_to_fmap alist_to_fmap_1_v -/
theorem alist_to_fmap_1_v_thm {β : Type} [Nonempty β] (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE INT b)) (FMAP_TYPE int_cmp INT b) alist_to_fmap alist_to_fmap_1_v := by replayed

/- HOL4:  [.] (a --> LIST_TYPE (PAIR_TYPE a b) --> LIST_TYPE (PAIR_TYPE a b)) ADELKEY alist_adelkey_v -/
theorem alist_adelkey_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    EqualityType a → Arrow a (Arrow (LIST_TYPE (PAIR_TYPE a b)) (LIST_TYPE (PAIR_TYPE a b))) ADELKEY alist_adelkey_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> LIST_TYPE NUM) COUNT_LIST_AUX rich_list_count_list_aux_v -/
theorem rich_list_count_list_aux_v_thm :
    Arrow NUM (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) rich_list.COUNT_LIST_AUX rich_list_count_list_aux_v := by replayed

/- HOL4: ((b --> c --> a) --> PAIR_TYPE (LIST_TYPE b) b --> PAIR_TYPE (LIST_TYPE c) c --> PAIR_TYPE (LIST_TYPE a) a) bits_bitwise int_bitwise_bits_bitwise_v -/
theorem int_bitwise_bits_bitwise_v_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : β → v → Prop) (c : γ → v → Prop) (a : α → v → Prop) :
    Arrow (Arrow b (Arrow c a)) (Arrow (PAIR_TYPE (LIST_TYPE b) b) (Arrow (PAIR_TYPE (LIST_TYPE c) c) (PAIR_TYPE (LIST_TYPE a) a)))
      int_bitwise.bits_bitwise_gen int_bitwise_bits_bitwise_v := by replayed

/- HOL4: (a --> PAIR_TYPE (ERRORMONAD_ERROR_TYPE a e) (LIST_TYPE w)) return errorlogmonad_return_v -/
theorem errorlogmonad_return_v_thm {α ε ω : Type} [Nonempty α] [Nonempty ε] [Nonempty ω] (a : α → v → Prop) (e : ε → v → Prop) (w : ω → v → Prop) :
    Arrow a (PAIR_TYPE (ERRORMONAD_ERROR_TYPE a e) (LIST_TYPE w)) errorLogMonad.return_ errorlogmonad_return_v := by replayed

/- HOL4: (PAIR_TYPE (ERRORMONAD_ERROR_TYPE a e) (LIST_TYPE l) --> (a --> PAIR_TYPE (ERRORMONAD_ERROR_TYPE b e) (LIST_TYPE l)) -->
     PAIR_TYPE (ERRORMONAD_ERROR_TYPE b e) (LIST_TYPE l)) bind errorlogmonad_bind_v -/
theorem errorlogmonad_bind_v_thm {α β ε ι : Type} [Nonempty α] [Nonempty β] [Nonempty ε] [Nonempty ι] (a : α → v → Prop) (b : β → v → Prop) (e : ε → v → Prop) (l : ι → v → Prop) :
    Arrow (PAIR_TYPE (ERRORMONAD_ERROR_TYPE a e) (LIST_TYPE l))
      (Arrow (Arrow a (PAIR_TYPE (ERRORMONAD_ERROR_TYPE b e) (LIST_TYPE l))) (PAIR_TYPE (ERRORMONAD_ERROR_TYPE b e) (LIST_TYPE l)))
      errorLogMonad.bind errorlogmonad_bind_v := by replayed

/- HOL4: (l --> PAIR_TYPE (ERRORMONAD_ERROR_TYPE UNIT_TYPE e) (LIST_TYPE l)) log errorlogmonad_log_v -/
theorem errorlogmonad_log_v_thm {ε ι : Type} [Nonempty ε] [Nonempty ι] (e : ε → v → Prop) (l : ι → v → Prop) :
    Arrow l (PAIR_TYPE (ERRORMONAD_ERROR_TYPE UNIT_TYPE e) (LIST_TYPE l)) errorLogMonad.log errorlogmonad_log_v := by replayed

/- HOL4: (e --> PAIR_TYPE (ERRORMONAD_ERROR_TYPE a e) (LIST_TYPE l)) error errorlogmonad_error_v -/
theorem errorlogmonad_error_v_thm {α ε ι : Type} [Nonempty α] [Nonempty ε] [Nonempty ι] (a : α → v → Prop) (e : ε → v → Prop) (l : ι → v → Prop) :
    Arrow e (PAIR_TYPE (ERRORMONAD_ERROR_TYPE a e) (LIST_TYPE l)) errorLogMonad.error errorlogmonad_error_v := by replayed

end hol_baseProg
