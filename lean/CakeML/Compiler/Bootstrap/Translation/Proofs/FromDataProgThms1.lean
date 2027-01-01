import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.StackAlloc
import CakeML.Compiler.Backend.StackRemove
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BackendMetadataSizes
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
import CakeML.Prelude.WordLangSizes
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Ast
import CakeML.Semantics.FpSem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg10
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg3
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg4
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg6
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg7
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg8
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg9
import CakeML.Replay.FromDataProofs24
import CakeML.Replay.FromDataProofs25
import CakeML.Replay.FromDataProofs26
import CakeML.Replay.FromDataProofs27
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace from_dataProg
open HOL
open AstProg (OPB_TYPE SHIFT_TYPE TEST_TYPE THUNK_MODE_TYPE)
open ag32Prog (ASM_ASM_CONFIG_TYPE ASM_CMP_TYPE ASM_FP_TYPE ASM_REG_IMM_TYPE)
open asm (arch_width asm_config cmp fp reg_imm)
open ast (Ror opb shift test thunk_mode)
open backend (from_data)
open backend_common (is_exn_tag metadata opw smallnum_op)
open closLang (const_part op)
open data_to_word (AddNumSize Add_code Add_location AllocVar AnyArith_code AnyArith_location AnyHeader AppendLenLoop_code AppendLenLoop_location AppendMainLoop_code AppendMainLoop_location Append_code Append_location AssignCmp BignumHalt Bignum_location ByteCopyAdd_code ByteCopyAdd_location ByteCopyAlign_code ByteCopyAlign_location ByteCopyLoop_code ByteCopyLoop_location ByteCopyNewInit_code ByteCopyNew_code ByteCopyNew_location ByteCopyShiftWords_code ByteCopySub_code ByteCopySub_location ByteCopyWords_code ByteCopy_code ByteCopy_location Compare1_code Compare1_location Compare_code Compare_location Div_code Div_location Equal1_code Equal1_location Equal_code Equal_location FromList1_code FromList1_location FromList_code FromList_location GiveUp InstallData_code InstallData_location Install_code Install_location LoadBignum LoadWord64 LongDiv1_code LongDiv1_location LongDiv_code LongDiv_location MakeBytes Make_ptr_bits_code Maxout_bits_code MemCopy_code MemCopy_location MemEqList Mod_code Mod_location Mul_code Mul_location RefArray_code RefArray_location RefByte_code RefByte_location Replicate_code Replicate_location ScanByte_bulk ScanByte_code ScanByte_step ScanByte_tail_code ScanByte_word_body ScanEq_code ScanEq_location ScanNeq_code ScanNeq_location SetBool ShiftVar ShiftW8 SilentFFI SmallDivMod SmallLsr Smallnum SmallnumCompare SmallnumDiv SmallnumDivCall SmallnumDivLoop SmallnumDivMod SmallnumDivMod_code SmallnumDivMod_location SmallnumMul SmallnumUnsignedDiv StoreAnyConsts StoreEach StringCmpLoop_code StringCmpLoop_location Sub_code Sub_location WordCopyAdd_code WordCopyAdd_location WordCopyLoop_code WordCopyLoop_location WordCopySub_code WordCopySub_location WordCopy_code WordCopy_location WordOp64_on_32 WordShift64_on_32 WordShiftVar64 WordShiftVar64_on_32 WriteLastByte_aux WriteLastBytes WriteWord32_on_32 WriteWord64 WriteWord64_on_32 XorLoop_code XorLoop_location adjust_set adjust_sets adjust_var all_ones arg1 arg2 arg3 arg4 assign assign_Add assign_AllocThunk assign_BoolNot assign_BoolTest assign_BoundsCheckArray assign_BoundsCheckBit assign_BoundsCheckBlock assign_BoundsCheckByte assign_Build assign_ConfigGC assign_Cons assign_ConsExtend assign_Const assign_CopyByte assign_CopyWord assign_DerefBit assign_DerefByte assign_Div assign_El assign_ElemAt assign_Equal assign_EqualConst assign_FFI assign_FP_bop assign_FP_cmp assign_FP_top assign_FP_uop assign_FinaliseCons assign_FromList assign_Global assign_Install assign_IsSmallnum assign_LenEq assign_Length assign_LengthBlock assign_LengthByte assign_Less assign_LessEq assign_ListAppend assign_Mod assign_Mult assign_MutCons assign_PolyCompare assign_PtrEq assign_Ref assign_RefArray assign_RefByte assign_ScanByte assign_SetGlobal assign_SetGlobalsPtr assign_Smallnum assign_StringCmp assign_Sub assign_TagEq assign_TagLenEq assign_Update assign_UpdateBit assign_UpdateByte assign_UpdateThunk assign_WordFromInt assign_WordFromWord assign_WordOpW64 assign_WordOpW8 assign_WordShiftVarW64 assign_WordShiftVarW8 assign_WordShiftW64 assign_WordShiftW8 assign_WordTest assign_WordToInt assign_XorByte comp compile compile_part const_parts_to_words encode_header force_thunk fp_bop_inst fp_cmp_inst fp_top_inst fp_uop_inst get_gen_size get_lowerbits get_names list_Seq lookup_mem lookup_word_op make_byte_header make_header make_ptr maxout_bits part_to_words parts_to_words ptr_bits real_addr real_bit_offset real_byte_offset real_offset tag_mask word64_tag word_op_type write_bytes)
open explorerProg (BACKEND_COMMON_METADATA_TYPE BACKEND_COMMON_OPW_TYPE BACKEND_COMMON_SMALLNUM_OP_TYPE CLOSLANG_CONST_PART_TYPE CLOSLANG_OP_TYPE DATALANG_PROG_TYPE FPSEM_FP_BOP_TYPE FPSEM_FP_CMP_TYPE FPSEM_FP_TOP_TYPE FPSEM_FP_UOP_TYPE)
open fpSem (fp_bop fp_cmp_t fp_top fp_uop)
open from_labProg (ASM_ARCH_WIDTH_TYPE BACKEND_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE WORD_TO_WORD_CONFIG_TYPE)
open from_wordProg (WORDLANG_EXP_TYPE WORDLANG_PROG_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open ml_translator (Arrow BOOL INT LIST_TYPE NUM PAIR_TYPE PRECONDITION STRING_TYPE UNIT_TYPE WORD)
open mlstring (mlstring)
open semanticPrimitives (v)
open sptree (fromList)
open std_prelude (OPTION_TYPE)
open wordLang (exp)
open word_bignum (generated_bignum_stubs)

/- HOL4: (UNIT_TYPE --> LIST_TYPE (PAIR_TYPE NUM STRING_TYPE)) stub_names word_to_stack_stub_names_v -/
theorem word_to_stack_stub_names_v_thm :
    Arrow UNIT_TYPE (LIST_TYPE (PAIR_TYPE NUM STRING_TYPE)) word_to_stack.stub_names word_to_stack_stub_names_v := by replayed

/- HOL4: (NUM --> NUM --> LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM WORDLANG_PROG_TYPE))) generated_bignum_stubs
    word_bignum_generated_bignum_stubs_v -/
theorem word_bignum_generated_bignum_stubs_v_thm :
    Arrow NUM (Arrow NUM (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM WORDLANG_PROG_TYPE)))) generated_bignum_stubs
      word_bignum_generated_bignum_stubs_v := by replayed

/- HOL4: (UNIT_TYPE --> LIST_TYPE (PAIR_TYPE NUM STRING_TYPE)) stub_names stack_remove_stub_names_v -/
theorem stack_remove_stub_names_v_thm :
    Arrow UNIT_TYPE (LIST_TYPE (PAIR_TYPE NUM STRING_TYPE)) stack_remove.stub_names stack_remove_stub_names_v := by replayed

/- HOL4: (UNIT_TYPE --> LIST_TYPE (PAIR_TYPE NUM STRING_TYPE)) stub_names stack_alloc_stub_names_v -/
theorem stack_alloc_stub_names_v_thm :
    Arrow UNIT_TYPE (LIST_TYPE (PAIR_TYPE NUM STRING_TYPE)) stack_alloc.stub_names stack_alloc_stub_names_v := by replayed

/- HOL4: (LIST_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) fromList sptree_fromlist_v -/
theorem sptree_fromlist_v_thm :
    Arrow (LIST_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) fromList sptree_fromlist_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE INT) REPLICATE rich_list_replicate_3_v -/
theorem rich_list_replicate_3_v_thm :
    Arrow NUM (Arrow INT (LIST_TYPE INT)) REPLICATE rich_list_replicate_3_v := by replayed

/- HOL4: NUM XorLoop_location data_to_word_xorloop_location_v -/
theorem data_to_word_xorloop_location_v_thm : NUM XorLoop_location data_to_word_xorloop_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) XorLoop_code data_to_word_xorloop_code_v -/
theorem data_to_word_xorloop_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE XorLoop_code data_to_word_xorloop_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> WORDLANG_PROG_TYPE) WriteWord64 data_to_word_writeword64_v -/
theorem data_to_word_writeword64_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE))) WriteWord64
      data_to_word_writeword64_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> NUM --> WORDLANG_PROG_TYPE) WriteWord64_on_32
    data_to_word_writeword64_on_32_v -/
theorem data_to_word_writeword64_on_32_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE)))) WriteWord64_on_32
      data_to_word_writeword64_on_32_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> WORDLANG_PROG_TYPE) WriteWord32_on_32
    data_to_word_writeword32_on_32_v -/
theorem data_to_word_writeword32_on_32_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE))) WriteWord32_on_32
      data_to_word_writeword32_on_32_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> WORDLANG_PROG_TYPE) WriteLastBytes data_to_word_writelastbytes_v -/
theorem data_to_word_writelastbytes_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE))) WriteLastBytes
      data_to_word_writelastbytes_v := by replayed

/- HOL4: (INT --> NUM --> NUM --> NUM --> WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) WriteLastByte_aux
    data_to_word_writelastbyte_aux_v -/
theorem data_to_word_writelastbyte_aux_v_thm :
    Arrow INT (Arrow NUM (Arrow NUM (Arrow NUM (Arrow WORDLANG_PROG_TYPE WORDLANG_PROG_TYPE)))) WriteLastByte_aux
      data_to_word_writelastbyte_aux_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> LIST_TYPE WORD8 --> LIST_TYPE INT --> LIST_TYPE INT) write_bytes
    data_to_word_write_bytes_v -/
theorem data_to_word_write_bytes_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow (LIST_TYPE WORD) (Arrow (LIST_TYPE INT) (LIST_TYPE INT))) write_bytes
      data_to_word_write_bytes_v := by replayed

/- HOL4: (SHIFT_TYPE --> WORDLANG_PROG_TYPE) WordShiftVar64 data_to_word_wordshiftvar64_v -/
theorem data_to_word_wordshiftvar64_v_thm :
    Arrow SHIFT_TYPE WORDLANG_PROG_TYPE WordShiftVar64 data_to_word_wordshiftvar64_v := by replayed

/- HOL4: (SHIFT_TYPE --> WORDLANG_PROG_TYPE) WordShiftVar64_on_32 data_to_word_wordshiftvar64_on_32_v -/
theorem data_to_word_wordshiftvar64_on_32_v_thm :
    Arrow SHIFT_TYPE WORDLANG_PROG_TYPE WordShiftVar64_on_32 data_to_word_wordshiftvar64_on_32_v := by replayed

/- HOL4: (SHIFT_TYPE --> NUM --> WORDLANG_PROG_TYPE) WordShift64_on_32 data_to_word_wordshift64_on_32_v -/
theorem data_to_word_wordshift64_on_32_v_thm :
    Arrow SHIFT_TYPE (Arrow NUM WORDLANG_PROG_TYPE) WordShift64_on_32 data_to_word_wordshift64_on_32_v := by replayed

/- HOL4: (BACKEND_COMMON_OPW_TYPE --> WORDLANG_PROG_TYPE) WordOp64_on_32 data_to_word_wordop64_on_32_v -/
theorem data_to_word_wordop64_on_32_v_thm :
    Arrow BACKEND_COMMON_OPW_TYPE WORDLANG_PROG_TYPE WordOp64_on_32 data_to_word_wordop64_on_32_v := by replayed

/- HOL4: NUM WordCopySub_location data_to_word_wordcopysub_location_v -/
theorem data_to_word_wordcopysub_location_v_thm :
    NUM WordCopySub_location data_to_word_wordcopysub_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) WordCopySub_code data_to_word_wordcopysub_code_v -/
theorem data_to_word_wordcopysub_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE WordCopySub_code data_to_word_wordcopysub_code_v := by replayed

/- HOL4: NUM WordCopyLoop_location data_to_word_wordcopyloop_location_v -/
theorem data_to_word_wordcopyloop_location_v_thm :
    NUM WordCopyLoop_location data_to_word_wordcopyloop_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) WordCopyLoop_code data_to_word_wordcopyloop_code_v -/
theorem data_to_word_wordcopyloop_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE WordCopyLoop_code data_to_word_wordcopyloop_code_v := by replayed

/- HOL4: NUM WordCopyAdd_location data_to_word_wordcopyadd_location_v -/
theorem data_to_word_wordcopyadd_location_v_thm :
    NUM WordCopyAdd_location data_to_word_wordcopyadd_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) WordCopyAdd_code data_to_word_wordcopyadd_code_v -/
theorem data_to_word_wordcopyadd_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE WordCopyAdd_code data_to_word_wordcopyadd_code_v := by replayed

/- HOL4: NUM WordCopy_location data_to_word_wordcopy_location_v -/
theorem data_to_word_wordcopy_location_v_thm : NUM WordCopy_location data_to_word_wordcopy_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) WordCopy_code data_to_word_wordcopy_code_v -/
theorem data_to_word_wordcopy_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE WordCopy_code data_to_word_wordcopy_code_v := by replayed

/- HOL4: NUM word64_tag data_to_word_word64_tag_v -/
theorem data_to_word_word64_tag_v_thm : NUM word64_tag data_to_word_word64_tag_v := by replayed

/- HOL4: WORDLANG_EXP_TYPE Unit data_to_word_unit_v -/
theorem data_to_word_unit_v_thm : WORDLANG_EXP_TYPE data_to_word.Unit data_to_word_unit_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> INT) tag_mask data_to_word_tag_mask_v -/
theorem data_to_word_tag_mask_v_thm : Arrow DATA_TO_WORD_CONFIG_TYPE INT tag_mask data_to_word_tag_mask_v := by replayed

/- HOL4: NUM Sub_location data_to_word_sub_location_v -/
theorem data_to_word_sub_location_v_thm : NUM Sub_location data_to_word_sub_location_v := by replayed

/- HOL4: WORDLANG_PROG_TYPE Sub_code data_to_word_sub_code_v -/
theorem data_to_word_sub_code_v_thm : WORDLANG_PROG_TYPE Sub_code data_to_word_sub_code_v := by replayed

/- HOL4: (UNIT_TYPE --> LIST_TYPE (PAIR_TYPE NUM STRING_TYPE)) stub_names data_to_word_stub_names_v -/
theorem data_to_word_stub_names_v_thm :
    Arrow UNIT_TYPE (LIST_TYPE (PAIR_TYPE NUM STRING_TYPE)) data_to_word.stub_names data_to_word_stub_names_v := by replayed

/- HOL4: NUM StringCmpLoop_location data_to_word_stringcmploop_location_v -/
theorem data_to_word_stringcmploop_location_v_thm :
    NUM StringCmpLoop_location data_to_word_stringcmploop_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) StringCmpLoop_code data_to_word_stringcmploop_code_v -/
theorem data_to_word_stringcmploop_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE StringCmpLoop_code data_to_word_stringcmploop_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> LIST_TYPE NUM --> NUM --> WORDLANG_PROG_TYPE) StoreEach data_to_word_storeeach_v -/
theorem data_to_word_storeeach_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow (LIST_TYPE NUM) (Arrow NUM WORDLANG_PROG_TYPE))) StoreEach
      data_to_word_storeeach_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE (PAIR_TYPE BOOL INT) --> PAIR_TYPE BOOL INT --> WORDLANG_PROG_TYPE) StoreAnyConsts
    data_to_word_storeanyconsts_v -/
theorem data_to_word_storeanyconsts_v_thm :
    Arrow NUM
      (Arrow NUM (Arrow NUM (Arrow (LIST_TYPE (PAIR_TYPE BOOL INT)) (Arrow (PAIR_TYPE BOOL INT) WORDLANG_PROG_TYPE))))
      StoreAnyConsts data_to_word_storeanyconsts_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) SmallnumUnsignedDiv data_to_word_smallnumunsigneddiv_v -/
theorem data_to_word_smallnumunsigneddiv_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE SmallnumUnsignedDiv data_to_word_smallnumunsigneddiv_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> WORDLANG_PROG_TYPE) SmallnumMul data_to_word_smallnummul_v -/
theorem data_to_word_smallnummul_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE))) SmallnumMul
      data_to_word_smallnummul_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) SmallnumDivMod data_to_word_smallnumdivmod_v -/
theorem data_to_word_smallnumdivmod_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE SmallnumDivMod data_to_word_smallnumdivmod_v := by replayed

/- HOL4: NUM SmallnumDivMod_location data_to_word_smallnumdivmod_location_v -/
theorem data_to_word_smallnumdivmod_location_v_thm :
    NUM SmallnumDivMod_location data_to_word_smallnumdivmod_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) SmallnumDivMod_code data_to_word_smallnumdivmod_code_v -/
theorem data_to_word_smallnumdivmod_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE SmallnumDivMod_code data_to_word_smallnumdivmod_code_v := by replayed

/- HOL4: (NUM --> NUM --> WORDLANG_PROG_TYPE) SmallnumDivLoop data_to_word_smallnumdivloop_v -/
theorem data_to_word_smallnumdivloop_v_thm :
    Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE) SmallnumDivLoop data_to_word_smallnumdivloop_v := by replayed

/- HOL4: (BOOL --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM --> WORDLANG_PROG_TYPE)
    SmallnumDivCall data_to_word_smallnumdivcall_v -/
theorem data_to_word_smallnumdivcall_v_thm :
    Arrow BOOL
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE))))))
      SmallnumDivCall data_to_word_smallnumdivcall_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM -->
   NUM --> WORDLANG_PROG_TYPE) SmallnumDiv data_to_word_smallnumdiv_v -/
theorem data_to_word_smallnumdiv_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow BOOL
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE)))))))
      SmallnumDiv data_to_word_smallnumdiv_v := by replayed

/- HOL4: (ASM_CMP_TYPE --> NUM --> NUM --> NUM --> WORDLANG_PROG_TYPE) SmallnumCompare data_to_word_smallnumcompare_v -/
theorem data_to_word_smallnumcompare_v_thm :
    Arrow ASM_CMP_TYPE (Arrow NUM (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE))) SmallnumCompare
      data_to_word_smallnumcompare_v := by replayed

/- HOL4: (INT --> INT) Smallnum data_to_word_smallnum_v -/
theorem data_to_word_smallnum_v_thm : Arrow INT INT Smallnum data_to_word_smallnum_v := by replayed

/- HOL4: (WORDLANG_EXP_TYPE --> NUM --> WORDLANG_EXP_TYPE) SmallLsr data_to_word_smalllsr_v -/
theorem data_to_word_smalllsr_v_thm :
    Arrow WORDLANG_EXP_TYPE (Arrow NUM WORDLANG_EXP_TYPE) SmallLsr data_to_word_smalllsr_v := by replayed

/- HOL4: (BOOL --> NUM --> NUM --> WORDLANG_PROG_TYPE) SmallDivMod data_to_word_smalldivmod_v -/
theorem data_to_word_smalldivmod_v_thm :
    Arrow BOOL (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE)) SmallDivMod data_to_word_smalldivmod_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) -->
   WORDLANG_PROG_TYPE) SilentFFI data_to_word_silentffi_v -/
theorem data_to_word_silentffi_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) WORDLANG_PROG_TYPE)) SilentFFI
      data_to_word_silentffi_v := by replayed

/- HOL4: (NUM --> SHIFT_TYPE --> WORDLANG_EXP_TYPE --> WORDLANG_EXP_TYPE --> WORDLANG_EXP_TYPE) ShiftW8 data_to_word_shiftw8_v -/
theorem data_to_word_shiftw8_v_thm :
    Arrow NUM (Arrow SHIFT_TYPE (Arrow WORDLANG_EXP_TYPE (Arrow WORDLANG_EXP_TYPE WORDLANG_EXP_TYPE))) ShiftW8
      data_to_word_shiftw8_v := by replayed

/- HOL4: PRECONDITION (v2 ≠ 0 ∨ v4 ≠ Ror) ⇒
  (Eq NUM v2 --> Eq SHIFT_TYPE v4 --> Eq NUM v5 --> Eq NUM v3 --> WORDLANG_EXP_TYPE) ShiftVar data_to_word_shiftvar_v -/
theorem data_to_word_shiftvar_v_thm (v2 : Nat) (v4 : shift) (v5 : Nat) (v3 : Nat) :
    PRECONDITION (¬v2 = 0 ∨ ¬v4 = Ror) →
      Arrow (ml_translator.Eq NUM v2)
        (Arrow (ml_translator.Eq SHIFT_TYPE v4)
          (Arrow (ml_translator.Eq NUM v5) (Arrow (ml_translator.Eq NUM v3) WORDLANG_EXP_TYPE)))
        ShiftVar data_to_word_shiftvar_v := by replayed

/- HOL4: (NUM --> ASM_CMP_TYPE --> NUM --> ASM_REG_IMM_TYPE --> WORDLANG_PROG_TYPE) SetBool data_to_word_setbool_v -/
theorem data_to_word_setbool_v_thm :
    Arrow NUM (Arrow ASM_CMP_TYPE (Arrow NUM (Arrow ASM_REG_IMM_TYPE WORDLANG_PROG_TYPE))) SetBool data_to_word_setbool_v := by replayed

/- HOL4: NUM ScanNeq_location data_to_word_scanneq_location_v -/
theorem data_to_word_scanneq_location_v_thm : NUM ScanNeq_location data_to_word_scanneq_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) ScanNeq_code data_to_word_scanneq_code_v -/
theorem data_to_word_scanneq_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE ScanNeq_code data_to_word_scanneq_code_v := by replayed

/- HOL4: NUM ScanEq_location data_to_word_scaneq_location_v -/
theorem data_to_word_scaneq_location_v_thm : NUM ScanEq_location data_to_word_scaneq_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) ScanEq_code data_to_word_scaneq_code_v -/
theorem data_to_word_scaneq_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE ScanEq_code data_to_word_scaneq_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL --> WORDLANG_PROG_TYPE) ScanByte_word_body data_to_word_scanbyte_word_body_v -/
theorem data_to_word_scanbyte_word_body_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow BOOL WORDLANG_PROG_TYPE) ScanByte_word_body data_to_word_scanbyte_word_body_v := by replayed

/- HOL4: (BOOL --> WORDLANG_PROG_TYPE) ScanByte_tail_code data_to_word_scanbyte_tail_code_v -/
theorem data_to_word_scanbyte_tail_code_v_thm :
    Arrow BOOL WORDLANG_PROG_TYPE ScanByte_tail_code data_to_word_scanbyte_tail_code_v := by replayed

/- HOL4: (BOOL --> WORDLANG_PROG_TYPE) ScanByte_step data_to_word_scanbyte_step_v -/
theorem data_to_word_scanbyte_step_v_thm :
    Arrow BOOL WORDLANG_PROG_TYPE ScanByte_step data_to_word_scanbyte_step_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL --> WORDLANG_PROG_TYPE) ScanByte_code data_to_word_scanbyte_code_v -/
theorem data_to_word_scanbyte_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow BOOL WORDLANG_PROG_TYPE) ScanByte_code data_to_word_scanbyte_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL --> WORDLANG_PROG_TYPE) ScanByte_bulk data_to_word_scanbyte_bulk_v -/
theorem data_to_word_scanbyte_bulk_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow BOOL WORDLANG_PROG_TYPE) ScanByte_bulk data_to_word_scanbyte_bulk_v := by replayed

/- HOL4: NUM Replicate_location data_to_word_replicate_location_v -/
theorem data_to_word_replicate_location_v_thm : NUM Replicate_location data_to_word_replicate_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) Replicate_code data_to_word_replicate_code_v -/
theorem data_to_word_replicate_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE Replicate_code data_to_word_replicate_code_v := by replayed

/- HOL4: NUM RefByte_location data_to_word_refbyte_location_v -/
theorem data_to_word_refbyte_location_v_thm : NUM RefByte_location data_to_word_refbyte_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) RefByte_code data_to_word_refbyte_code_v -/
theorem data_to_word_refbyte_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE RefByte_code data_to_word_refbyte_code_v := by replayed

/- HOL4: NUM RefArray_location data_to_word_refarray_location_v -/
theorem data_to_word_refarray_location_v_thm : NUM RefArray_location data_to_word_refarray_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) RefArray_code data_to_word_refarray_code_v -/
theorem data_to_word_refarray_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE RefArray_code data_to_word_refarray_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> WORDLANG_EXP_TYPE) real_offset data_to_word_real_offset_v -/
theorem data_to_word_real_offset_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM WORDLANG_EXP_TYPE) real_offset data_to_word_real_offset_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> WORDLANG_EXP_TYPE) real_byte_offset data_to_word_real_byte_offset_v -/
theorem data_to_word_real_byte_offset_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM WORDLANG_EXP_TYPE) real_byte_offset data_to_word_real_byte_offset_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> WORDLANG_EXP_TYPE) real_bit_offset data_to_word_real_bit_offset_v -/
theorem data_to_word_real_bit_offset_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM WORDLANG_EXP_TYPE) real_bit_offset data_to_word_real_bit_offset_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> WORDLANG_EXP_TYPE) real_addr data_to_word_real_addr_v -/
theorem data_to_word_real_addr_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM WORDLANG_EXP_TYPE) real_addr data_to_word_real_addr_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> INT) ptr_bits data_to_word_ptr_bits_v -/
theorem data_to_word_ptr_bits_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM INT)) ptr_bits data_to_word_ptr_bits_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> SPTREE_SPT_TYPE (PAIR_TYPE BOOL INT) --> NUM --> LIST_TYPE CLOSLANG_CONST_PART_TYPE -->
   INT --> OPTION_TYPE (PAIR_TYPE (PAIR_TYPE BOOL INT) (LIST_TYPE (PAIR_TYPE BOOL INT)))) parts_to_words
    data_to_word_parts_to_words_v -/
theorem data_to_word_parts_to_words_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE BOOL INT))
        (Arrow NUM
          (Arrow (LIST_TYPE CLOSLANG_CONST_PART_TYPE)
            (Arrow INT (OPTION_TYPE (PAIR_TYPE (PAIR_TYPE BOOL INT) (LIST_TYPE (PAIR_TYPE BOOL INT))))))))
      parts_to_words data_to_word_parts_to_words_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> SPTREE_SPT_TYPE (PAIR_TYPE BOOL INT) --> CLOSLANG_CONST_PART_TYPE --> INT -->
   OPTION_TYPE (PAIR_TYPE (PAIR_TYPE BOOL INT) (LIST_TYPE (PAIR_TYPE BOOL INT)))) part_to_words
    data_to_word_part_to_words_v -/
theorem data_to_word_part_to_words_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE BOOL INT))
        (Arrow CLOSLANG_CONST_PART_TYPE
          (Arrow INT (OPTION_TYPE (PAIR_TYPE (PAIR_TYPE BOOL INT) (LIST_TYPE (PAIR_TYPE BOOL INT)))))))
      part_to_words data_to_word_part_to_words_v := by replayed

/- HOL4: NUM Mul_location data_to_word_mul_location_v -/
theorem data_to_word_mul_location_v_thm : NUM Mul_location data_to_word_mul_location_v := by replayed

/- HOL4: WORDLANG_PROG_TYPE Mul_code data_to_word_mul_code_v -/
theorem data_to_word_mul_code_v_thm : WORDLANG_PROG_TYPE Mul_code data_to_word_mul_code_v := by replayed

/- HOL4: NUM Mod_location data_to_word_mod_location_v -/
theorem data_to_word_mod_location_v_thm : NUM Mod_location data_to_word_mod_location_v := by replayed

/- HOL4: WORDLANG_PROG_TYPE Mod_code data_to_word_mod_code_v -/
theorem data_to_word_mod_code_v_thm : WORDLANG_PROG_TYPE Mod_code data_to_word_mod_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> INT --> LIST_TYPE INT --> WORDLANG_PROG_TYPE) MemEqList data_to_word_memeqlist_v -/
theorem data_to_word_memeqlist_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow INT (Arrow (LIST_TYPE INT) WORDLANG_PROG_TYPE)) MemEqList
      data_to_word_memeqlist_v := by replayed

/- HOL4: NUM MemCopy_location data_to_word_memcopy_location_v -/
theorem data_to_word_memcopy_location_v_thm : NUM MemCopy_location data_to_word_memcopy_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) MemCopy_code data_to_word_memcopy_code_v -/
theorem data_to_word_memcopy_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE MemCopy_code data_to_word_memcopy_code_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> INT) maxout_bits data_to_word_maxout_bits_v -/
theorem data_to_word_maxout_bits_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM INT)) maxout_bits data_to_word_maxout_bits_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> WORDLANG_PROG_TYPE) Maxout_bits_code data_to_word_maxout_bits_code_v -/
theorem data_to_word_maxout_bits_code_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE))) Maxout_bits_code data_to_word_maxout_bits_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> WORDLANG_PROG_TYPE) MakeBytes data_to_word_makebytes_v -/
theorem data_to_word_makebytes_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM WORDLANG_PROG_TYPE) MakeBytes data_to_word_makebytes_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> INT --> INT --> NUM --> INT) make_ptr data_to_word_make_ptr_v -/
theorem data_to_word_make_ptr_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow INT (Arrow INT (Arrow NUM INT))) make_ptr data_to_word_make_ptr_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> WORDLANG_PROG_TYPE) Make_ptr_bits_code
    data_to_word_make_ptr_bits_code_v -/
theorem data_to_word_make_ptr_bits_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE))) Make_ptr_bits_code
      data_to_word_make_ptr_bits_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM) make_header data_to_word_make_header_v -/
theorem data_to_word_make_header_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM NUM)) make_header data_to_word_make_header_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL --> NUM --> NUM) make_byte_header data_to_word_make_byte_header_v -/
theorem data_to_word_make_byte_header_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow BOOL (Arrow NUM NUM)) make_byte_header data_to_word_make_byte_header_v := by replayed

/- HOL4: (BACKEND_COMMON_OPW_TYPE --> DATA_TO_WORD_WORD_OP_TYPE_TYPE) lookup_word_op data_to_word_lookup_word_op_v -/
theorem data_to_word_lookup_word_op_v_thm :
    Arrow BACKEND_COMMON_OPW_TYPE DATA_TO_WORD_WORD_OP_TYPE_TYPE lookup_word_op data_to_word_lookup_word_op_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE (PAIR_TYPE BOOL INT) --> NUM --> PAIR_TYPE BOOL INT) lookup_mem data_to_word_lookup_mem_v -/
theorem data_to_word_lookup_mem_v_thm :
    Arrow (SPTREE_SPT_TYPE (PAIR_TYPE BOOL INT)) (Arrow NUM (PAIR_TYPE BOOL INT)) lookup_mem data_to_word_lookup_mem_v := by replayed

/- HOL4: NUM LongDiv_location data_to_word_longdiv_location_v -/
theorem data_to_word_longdiv_location_v_thm : NUM LongDiv_location data_to_word_longdiv_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) LongDiv_code data_to_word_longdiv_code_v -/
theorem data_to_word_longdiv_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE LongDiv_code data_to_word_longdiv_code_v := by replayed

/- HOL4: NUM LongDiv1_location data_to_word_longdiv1_location_v -/
theorem data_to_word_longdiv1_location_v_thm : NUM LongDiv1_location data_to_word_longdiv1_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) LongDiv1_code data_to_word_longdiv1_code_v -/
theorem data_to_word_longdiv1_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE LongDiv1_code data_to_word_longdiv1_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> WORDLANG_PROG_TYPE) LoadWord64 data_to_word_loadword64_v -/
theorem data_to_word_loadword64_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE)) LoadWord64 data_to_word_loadword64_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> WORDLANG_PROG_TYPE) LoadBignum data_to_word_loadbignum_v -/
theorem data_to_word_loadbignum_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE))) LoadBignum
      data_to_word_loadbignum_v := by replayed

/- HOL4: (LIST_TYPE WORDLANG_PROG_TYPE --> WORDLANG_PROG_TYPE) list_Seq data_to_word_list_seq_v -/
theorem data_to_word_list_seq_v_thm :
    Arrow (LIST_TYPE WORDLANG_PROG_TYPE) WORDLANG_PROG_TYPE list_Seq data_to_word_list_seq_v := by replayed

/- HOL4: NUM InstallData_location data_to_word_installdata_location_v -/
theorem data_to_word_installdata_location_v_thm :
    NUM InstallData_location data_to_word_installdata_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) InstallData_code data_to_word_installdata_code_v -/
theorem data_to_word_installdata_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE InstallData_code data_to_word_installdata_code_v := by replayed

/- HOL4: NUM Install_location data_to_word_install_location_v -/
theorem data_to_word_install_location_v_thm : NUM Install_location data_to_word_install_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) Install_code data_to_word_install_code_v -/
theorem data_to_word_install_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE Install_code data_to_word_install_code_v := by replayed

/- HOL4: WORDLANG_PROG_TYPE GiveUp data_to_word_giveup_v -/
theorem data_to_word_giveup_v_thm : WORDLANG_PROG_TYPE GiveUp data_to_word_giveup_v := by replayed

/- HOL4: (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> SPTREE_SPT_TYPE UNIT_TYPE) get_names data_to_word_get_names_v -/
theorem data_to_word_get_names_v_thm :
    Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (SPTREE_SPT_TYPE UNIT_TYPE) get_names data_to_word_get_names_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> INT --> INT) get_lowerbits data_to_word_get_lowerbits_v -/
theorem data_to_word_get_lowerbits_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow INT INT) get_lowerbits data_to_word_get_lowerbits_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> LIST_TYPE NUM --> INT) get_gen_size data_to_word_get_gen_size_1_v -/
theorem data_to_word_get_gen_size_1_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow (LIST_TYPE NUM) INT) get_gen_size data_to_word_get_gen_size_1_v := by replayed

/- HOL4: NUM FromList_location data_to_word_fromlist_location_v -/
theorem data_to_word_fromlist_location_v_thm : NUM FromList_location data_to_word_fromlist_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) FromList_code data_to_word_fromlist_code_v -/
theorem data_to_word_fromlist_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE FromList_code data_to_word_fromlist_code_v := by replayed

/- HOL4: NUM FromList1_location data_to_word_fromlist1_location_v -/
theorem data_to_word_fromlist1_location_v_thm : NUM FromList1_location data_to_word_fromlist1_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) FromList1_code data_to_word_fromlist1_code_v -/
theorem data_to_word_fromlist1_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE FromList1_code data_to_word_fromlist1_code_v := by replayed

/- HOL4: (FPSEM_FP_UOP_TYPE --> ASM_FP_TYPE) fp_uop_inst data_to_word_fp_uop_inst_v -/
theorem data_to_word_fp_uop_inst_v_thm :
    Arrow FPSEM_FP_UOP_TYPE ASM_FP_TYPE fp_uop_inst data_to_word_fp_uop_inst_v := by replayed

/- HOL4: (FPSEM_FP_TOP_TYPE --> ASM_FP_TYPE) fp_top_inst data_to_word_fp_top_inst_v -/
theorem data_to_word_fp_top_inst_v_thm :
    Arrow FPSEM_FP_TOP_TYPE ASM_FP_TYPE fp_top_inst data_to_word_fp_top_inst_v := by replayed

/- HOL4: (FPSEM_FP_CMP_TYPE --> ASM_FP_TYPE) fp_cmp_inst data_to_word_fp_cmp_inst_v -/
theorem data_to_word_fp_cmp_inst_v_thm :
    Arrow FPSEM_FP_CMP_TYPE ASM_FP_TYPE fp_cmp_inst data_to_word_fp_cmp_inst_v := by replayed

/- HOL4: (FPSEM_FP_BOP_TYPE --> ASM_FP_TYPE) fp_bop_inst data_to_word_fp_bop_inst_v -/
theorem data_to_word_fp_bop_inst_v_thm :
    Arrow FPSEM_FP_BOP_TYPE ASM_FP_TYPE fp_bop_inst data_to_word_fp_bop_inst_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> OPTION_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE UNIT_TYPE)) --> NUM -->
   NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) force_thunk data_to_word_force_thunk_v -/
theorem data_to_word_force_thunk_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow (OPTION_TYPE (PAIR_TYPE NUM (SPTREE_SPT_TYPE UNIT_TYPE)))
            (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))
      force_thunk data_to_word_force_thunk_v := by replayed

/- HOL4: NUM Equal_location data_to_word_equal_location_v -/
theorem data_to_word_equal_location_v_thm : NUM Equal_location data_to_word_equal_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) Equal_code data_to_word_equal_code_v -/
theorem data_to_word_equal_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE Equal_code data_to_word_equal_code_v := by replayed

/- HOL4: NUM Equal1_location data_to_word_equal1_location_v -/
theorem data_to_word_equal1_location_v_thm : NUM Equal1_location data_to_word_equal1_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) Equal1_code data_to_word_equal1_code_v -/
theorem data_to_word_equal1_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE Equal1_code data_to_word_equal1_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> OPTION_TYPE NUM) encode_header data_to_word_encode_header_v -/
theorem data_to_word_encode_header_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (OPTION_TYPE NUM))) encode_header data_to_word_encode_header_v := by replayed

/- HOL4: NUM Div_location data_to_word_div_location_v -/
theorem data_to_word_div_location_v_thm : NUM Div_location data_to_word_div_location_v := by replayed

/- HOL4: WORDLANG_PROG_TYPE Div_code data_to_word_div_code_v -/
theorem data_to_word_div_code_v_thm : WORDLANG_PROG_TYPE Div_code data_to_word_div_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> LIST_TYPE CLOSLANG_CONST_PART_TYPE -->
   OPTION_TYPE (PAIR_TYPE (PAIR_TYPE BOOL INT) (LIST_TYPE (PAIR_TYPE BOOL INT)))) const_parts_to_words
    data_to_word_const_parts_to_words_v -/
theorem data_to_word_const_parts_to_words_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow (LIST_TYPE CLOSLANG_CONST_PART_TYPE)
        (OPTION_TYPE (PAIR_TYPE (PAIR_TYPE BOOL INT) (LIST_TYPE (PAIR_TYPE BOOL INT)))))
      const_parts_to_words data_to_word_const_parts_to_words_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORD_TO_WORD_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   PAIR_TYPE (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)))
     (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))) compile
    data_to_word_compile_v -/
theorem data_to_word_compile_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow WORD_TO_WORD_CONFIG_TYPE
        (Arrow ASM_ASM_CONFIG_TYPE
          (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
            (PAIR_TYPE (LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)))
              (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))))))
      compile data_to_word_compile_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE -->
   PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)) -->
   PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) compile_part
    data_to_word_compile_part_v -/
theorem data_to_word_compile_part_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE)))
        (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE WORDLANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
      (fun c x => compile_part c x) data_to_word_compile_part_v := by replayed

/- HOL4: NUM Compare_location data_to_word_compare_location_v -/
theorem data_to_word_compare_location_v_thm : NUM Compare_location data_to_word_compare_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) Compare_code data_to_word_compare_code_v -/
theorem data_to_word_compare_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE Compare_code data_to_word_compare_code_v := by replayed

/- HOL4: NUM Compare1_location data_to_word_compare1_location_v -/
theorem data_to_word_compare1_location_v_thm : NUM Compare1_location data_to_word_compare1_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) Compare1_code data_to_word_compare1_code_v -/
theorem data_to_word_compare1_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE Compare1_code data_to_word_compare1_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> DATALANG_PROG_TYPE --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) comp
    data_to_word_comp_v -/
theorem data_to_word_comp_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow DATALANG_PROG_TYPE (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))
      comp data_to_word_comp_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) ByteCopyWords_code data_to_word_bytecopywords_code_v -/
theorem data_to_word_bytecopywords_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE ByteCopyWords_code data_to_word_bytecopywords_code_v := by replayed

/- HOL4: NUM ByteCopySub_location data_to_word_bytecopysub_location_v -/
theorem data_to_word_bytecopysub_location_v_thm :
    NUM ByteCopySub_location data_to_word_bytecopysub_location_v := by replayed

/- HOL4: WORDLANG_PROG_TYPE ByteCopySub_code data_to_word_bytecopysub_code_v -/
theorem data_to_word_bytecopysub_code_v_thm :
    WORDLANG_PROG_TYPE ByteCopySub_code data_to_word_bytecopysub_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) ByteCopyShiftWords_code data_to_word_bytecopyshiftwords_code_v -/
theorem data_to_word_bytecopyshiftwords_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE ByteCopyShiftWords_code data_to_word_bytecopyshiftwords_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) ByteCopyNewInit_code data_to_word_bytecopynewinit_code_v -/
theorem data_to_word_bytecopynewinit_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE ByteCopyNewInit_code data_to_word_bytecopynewinit_code_v := by replayed

/- HOL4: NUM ByteCopyNew_location data_to_word_bytecopynew_location_v -/
theorem data_to_word_bytecopynew_location_v_thm :
    NUM ByteCopyNew_location data_to_word_bytecopynew_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) ByteCopyNew_code data_to_word_bytecopynew_code_v -/
theorem data_to_word_bytecopynew_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE ByteCopyNew_code data_to_word_bytecopynew_code_v := by replayed

/- HOL4: NUM ByteCopyLoop_location data_to_word_bytecopyloop_location_v -/
theorem data_to_word_bytecopyloop_location_v_thm :
    NUM ByteCopyLoop_location data_to_word_bytecopyloop_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) ByteCopyLoop_code data_to_word_bytecopyloop_code_v -/
theorem data_to_word_bytecopyloop_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE ByteCopyLoop_code data_to_word_bytecopyloop_code_v := by replayed

/- HOL4: NUM ByteCopyAlign_location data_to_word_bytecopyalign_location_v -/
theorem data_to_word_bytecopyalign_location_v_thm :
    NUM ByteCopyAlign_location data_to_word_bytecopyalign_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) ByteCopyAlign_code data_to_word_bytecopyalign_code_v -/
theorem data_to_word_bytecopyalign_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE ByteCopyAlign_code data_to_word_bytecopyalign_code_v := by replayed

/- HOL4: NUM ByteCopyAdd_location data_to_word_bytecopyadd_location_v -/
theorem data_to_word_bytecopyadd_location_v_thm :
    NUM ByteCopyAdd_location data_to_word_bytecopyadd_location_v := by replayed

/- HOL4: WORDLANG_PROG_TYPE ByteCopyAdd_code data_to_word_bytecopyadd_code_v -/
theorem data_to_word_bytecopyadd_code_v_thm :
    WORDLANG_PROG_TYPE ByteCopyAdd_code data_to_word_bytecopyadd_code_v := by replayed

/- HOL4: NUM ByteCopy_location data_to_word_bytecopy_location_v -/
theorem data_to_word_bytecopy_location_v_thm : NUM ByteCopy_location data_to_word_bytecopy_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) ByteCopy_code data_to_word_bytecopy_code_v -/
theorem data_to_word_bytecopy_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE ByteCopy_code data_to_word_bytecopy_code_v := by replayed

/- HOL4: (NUM --> WORDLANG_PROG_TYPE) BignumHalt data_to_word_bignumhalt_v -/
theorem data_to_word_bignumhalt_v_thm : Arrow NUM WORDLANG_PROG_TYPE BignumHalt data_to_word_bignumhalt_v := by replayed

/- HOL4: NUM Bignum_location data_to_word_bignum_location_v -/
theorem data_to_word_bignum_location_v_thm : NUM Bignum_location data_to_word_bignum_location_v := by replayed

/- HOL4: (NUM --> OPB_TYPE --> NUM --> NUM --> WORDLANG_PROG_TYPE) AssignCmp data_to_word_assigncmp_v -/
theorem data_to_word_assigncmp_v_thm :
    Arrow NUM (Arrow OPB_TYPE (Arrow NUM (Arrow NUM WORDLANG_PROG_TYPE))) AssignCmp data_to_word_assigncmp_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_XorByte data_to_word_assign_xorbyte_v -/
theorem data_to_word_assign_xorbyte_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_XorByte data_to_word_assign_xorbyte_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_WordToInt data_to_word_assign_wordtoint_v -/
theorem data_to_word_assign_wordtoint_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))
      assign_WordToInt data_to_word_assign_wordtoint_v := by replayed

/- HOL4: (NUM --> NUM --> TEST_TYPE --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_WordTest
    data_to_word_assign_wordtest_v -/
theorem data_to_word_assign_wordtest_v_thm :
    Arrow NUM (Arrow NUM (Arrow TEST_TYPE (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))) assign_WordTest
      data_to_word_assign_wordtest_v := by replayed

/- HOL4: (SHIFT_TYPE --> NUM --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM -->
   OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_WordShiftW8
    data_to_word_assign_wordshiftw8_v -/
theorem data_to_word_assign_wordshiftw8_v_thm :
    Arrow SHIFT_TYPE
      (Arrow NUM
        (Arrow DATA_TO_WORD_CONFIG_TYPE
          (Arrow NUM
            (Arrow NUM
              (Arrow NUM
                (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_WordShiftW8 data_to_word_assign_wordshiftw8_v := by replayed

/- HOL4: (SHIFT_TYPE --> NUM --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM -->
   OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_WordShiftW64
    data_to_word_assign_wordshiftw64_v -/
theorem data_to_word_assign_wordshiftw64_v_thm :
    Arrow SHIFT_TYPE
      (Arrow NUM
        (Arrow DATA_TO_WORD_CONFIG_TYPE
          (Arrow NUM
            (Arrow NUM
              (Arrow NUM
                (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_WordShiftW64 data_to_word_assign_wordshiftw64_v := by replayed

/- HOL4: (SHIFT_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) -->
   NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_WordShiftVarW8 data_to_word_assign_wordshiftvarw8_v -/
theorem data_to_word_assign_wordshiftvarw8_v_thm :
    Arrow SHIFT_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
                (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_WordShiftVarW8 data_to_word_assign_wordshiftvarw8_v := by replayed

/- HOL4: (SHIFT_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) -->
   NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_WordShiftVarW64 data_to_word_assign_wordshiftvarw64_v -/
theorem data_to_word_assign_wordshiftvarw64_v_thm :
    Arrow SHIFT_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
                (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_WordShiftVarW64 data_to_word_assign_wordshiftvarw64_v := by replayed

/- HOL4: (BACKEND_COMMON_OPW_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM -->
   OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_WordOpW8
    data_to_word_assign_wordopw8_v -/
theorem data_to_word_assign_wordopw8_v_thm :
    Arrow BACKEND_COMMON_OPW_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
                (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_WordOpW8 data_to_word_assign_wordopw8_v := by replayed

/- HOL4: (BACKEND_COMMON_OPW_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM -->
   OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_WordOpW64
    data_to_word_assign_wordopw64_v -/
theorem data_to_word_assign_wordopw64_v_thm :
    Arrow BACKEND_COMMON_OPW_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
                (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_WordOpW64 data_to_word_assign_wordopw64_v := by replayed

/- HOL4: (BOOL --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_WordFromWord data_to_word_assign_wordfromword_v -/
theorem data_to_word_assign_wordfromword_v_thm :
    Arrow BOOL
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_WordFromWord data_to_word_assign_wordfromword_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_WordFromInt data_to_word_assign_wordfromint_v -/
theorem data_to_word_assign_wordfromint_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))
      assign_WordFromInt data_to_word_assign_wordfromint_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> CLOSLANG_OP_TYPE --> LIST_TYPE NUM -->
   OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign data_to_word_assign_v -/
theorem data_to_word_assign_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow CLOSLANG_OP_TYPE
              (Arrow (LIST_TYPE NUM)
                (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign data_to_word_assign_v := by replayed

/- HOL4: (THUNK_MODE_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM)
    assign_UpdateThunk data_to_word_assign_updatethunk_v -/
theorem data_to_word_assign_updatethunk_v_thm :
    Arrow THUNK_MODE_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))
      assign_UpdateThunk data_to_word_assign_updatethunk_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM)
    assign_UpdateByte data_to_word_assign_updatebyte_v -/
theorem data_to_word_assign_updatebyte_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))) assign_UpdateByte
      data_to_word_assign_updatebyte_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM)
    assign_UpdateBit data_to_word_assign_updatebit_v -/
theorem data_to_word_assign_updatebit_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))) assign_UpdateBit
      data_to_word_assign_updatebit_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Update
    data_to_word_assign_update_v -/
theorem data_to_word_assign_update_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))) assign_Update
      data_to_word_assign_update_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_TagLenEq data_to_word_assign_tagleneq_v -/
theorem data_to_word_assign_tagleneq_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_TagLenEq data_to_word_assign_tagleneq_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_TagEq data_to_word_assign_tageq_v -/
theorem data_to_word_assign_tageq_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_TagEq data_to_word_assign_tageq_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Sub data_to_word_assign_sub_v -/
theorem data_to_word_assign_sub_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_Sub data_to_word_assign_sub_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> BOOL -->
   OPB_TYPE --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_StringCmp data_to_word_assign_stringcmp_v -/
theorem data_to_word_assign_stringcmp_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow BOOL (Arrow OPB_TYPE (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))))
      assign_StringCmp data_to_word_assign_stringcmp_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> BACKEND_COMMON_SMALLNUM_OP_TYPE --> NUM --> NUM -->
   OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Smallnum
    data_to_word_assign_smallnum_v -/
theorem data_to_word_assign_smallnum_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow BACKEND_COMMON_SMALLNUM_OP_TYPE
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
                (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_Smallnum data_to_word_assign_smallnum_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_SetGlobalsPtr
    data_to_word_assign_setglobalsptr_v -/
theorem data_to_word_assign_setglobalsptr_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))
      assign_SetGlobalsPtr data_to_word_assign_setglobalsptr_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_SetGlobal
    data_to_word_assign_setglobal_v -/
theorem data_to_word_assign_setglobal_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))
      assign_SetGlobal data_to_word_assign_setglobal_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> BOOL --> NUM -->
   NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_ScanByte data_to_word_assign_scanbyte_v -/
theorem data_to_word_assign_scanbyte_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow BOOL (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))))
      assign_ScanByte data_to_word_assign_scanbyte_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> BOOL --> NUM -->
   NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_RefByte data_to_word_assign_refbyte_v -/
theorem data_to_word_assign_refbyte_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow BOOL (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_RefByte data_to_word_assign_refbyte_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_RefArray data_to_word_assign_refarray_v -/
theorem data_to_word_assign_refarray_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_RefArray data_to_word_assign_refarray_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> LIST_TYPE NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Ref data_to_word_assign_ref_v -/
theorem data_to_word_assign_ref_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow (LIST_TYPE NUM) (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))
      assign_Ref data_to_word_assign_ref_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_PtrEq data_to_word_assign_ptreq_v -/
theorem data_to_word_assign_ptreq_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))) assign_PtrEq
      data_to_word_assign_ptreq_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_PolyCompare data_to_word_assign_polycompare_v -/
theorem data_to_word_assign_polycompare_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_PolyCompare data_to_word_assign_polycompare_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> LIST_TYPE NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM)
    assign_MutCons data_to_word_assign_mutcons_v -/
theorem data_to_word_assign_mutcons_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM (Arrow NUM (Arrow NUM (Arrow (LIST_TYPE NUM) (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))) assign_MutCons
      data_to_word_assign_mutcons_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Mult data_to_word_assign_mult_v -/
theorem data_to_word_assign_mult_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_Mult data_to_word_assign_mult_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Mod data_to_word_assign_mod_v -/
theorem data_to_word_assign_mod_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_Mod data_to_word_assign_mod_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_ListAppend data_to_word_assign_listappend_v -/
theorem data_to_word_assign_listappend_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_ListAppend data_to_word_assign_listappend_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_LessEq data_to_word_assign_lesseq_v -/
theorem data_to_word_assign_lesseq_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_LessEq data_to_word_assign_lesseq_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Less data_to_word_assign_less_v -/
theorem data_to_word_assign_less_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_Less data_to_word_assign_less_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_LengthByte data_to_word_assign_lengthbyte_v -/
theorem data_to_word_assign_lengthbyte_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))
      assign_LengthByte data_to_word_assign_lengthbyte_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_LengthBlock data_to_word_assign_lengthblock_v -/
theorem data_to_word_assign_lengthblock_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))
      assign_LengthBlock data_to_word_assign_lengthblock_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Length data_to_word_assign_length_v -/
theorem data_to_word_assign_length_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))
      assign_Length data_to_word_assign_length_v := by replayed

end from_dataProg
