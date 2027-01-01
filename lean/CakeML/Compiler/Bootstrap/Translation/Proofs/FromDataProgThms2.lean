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

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_LenEq data_to_word_assign_leneq_v -/
theorem data_to_word_assign_leneq_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_LenEq data_to_word_assign_leneq_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> BOOL --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_IsSmallnum
    data_to_word_assign_issmallnum_v -/
theorem data_to_word_assign_issmallnum_v_thm :
    Arrow ASM_ARCH_WIDTH_TYPE (Arrow BOOL (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))
      assign_IsSmallnum data_to_word_assign_issmallnum_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Install data_to_word_assign_install_v -/
theorem data_to_word_assign_install_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_Install data_to_word_assign_install_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Global
    data_to_word_assign_global_v -/
theorem data_to_word_assign_global_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))) assign_Global
      data_to_word_assign_global_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_FromList data_to_word_assign_fromlist_v -/
theorem data_to_word_assign_fromlist_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_FromList data_to_word_assign_fromlist_v := by replayed

/- HOL4: (FPSEM_FP_UOP_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM -->
   OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_FP_uop
    data_to_word_assign_fp_uop_v -/
theorem data_to_word_assign_fp_uop_v_thm :
    Arrow FPSEM_FP_UOP_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_FP_uop data_to_word_assign_fp_uop_v := by replayed

/- HOL4: (FPSEM_FP_TOP_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM -->
   OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_FP_top
    data_to_word_assign_fp_top_v -/
theorem data_to_word_assign_fp_top_v_thm :
    Arrow FPSEM_FP_TOP_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
                (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))))
      assign_FP_top data_to_word_assign_fp_top_v := by replayed

/- HOL4: (FPSEM_FP_CMP_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM -->
   OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_FP_cmp
    data_to_word_assign_fp_cmp_v -/
theorem data_to_word_assign_fp_cmp_v_thm :
    Arrow FPSEM_FP_CMP_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
                (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_FP_cmp data_to_word_assign_fp_cmp_v := by replayed

/- HOL4: (FPSEM_FP_BOP_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM -->
   OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_FP_bop
    data_to_word_assign_fp_bop_v -/
theorem data_to_word_assign_fp_bop_v_thm :
    Arrow FPSEM_FP_BOP_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
                (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_FP_bop data_to_word_assign_fp_bop_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_FinaliseCons data_to_word_assign_finalisecons_v -/
theorem data_to_word_assign_finalisecons_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))) assign_FinaliseCons
      data_to_word_assign_finalisecons_v := by replayed

/- HOL4: (STRING_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) -->
   NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_FFI data_to_word_assign_ffi_v -/
theorem data_to_word_assign_ffi_v_thm :
    Arrow STRING_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
                (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_FFI data_to_word_assign_ffi_v := by replayed

/- HOL4: (CLOSLANG_CONST_PART_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM -->
   OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_EqualConst
    data_to_word_assign_equalconst_v -/
theorem data_to_word_assign_equalconst_v_thm :
    Arrow CLOSLANG_CONST_PART_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_EqualConst data_to_word_assign_equalconst_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Equal data_to_word_assign_equal_v -/
theorem data_to_word_assign_equal_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_Equal data_to_word_assign_equal_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_ElemAt
    data_to_word_assign_elemat_v -/
theorem data_to_word_assign_elemat_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))
      assign_ElemAt data_to_word_assign_elemat_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_El
    data_to_word_assign_el_v -/
theorem data_to_word_assign_el_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))
      assign_El data_to_word_assign_el_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Div data_to_word_assign_div_v -/
theorem data_to_word_assign_div_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_Div data_to_word_assign_div_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_DerefByte
    data_to_word_assign_derefbyte_v -/
theorem data_to_word_assign_derefbyte_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))
      assign_DerefByte data_to_word_assign_derefbyte_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_DerefBit
    data_to_word_assign_derefbit_v -/
theorem data_to_word_assign_derefbit_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))
      assign_DerefBit data_to_word_assign_derefbit_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> LIST_TYPE NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_CopyWord data_to_word_assign_copyword_v -/
theorem data_to_word_assign_copyword_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow (LIST_TYPE NUM) (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))
      assign_CopyWord data_to_word_assign_copyword_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> LIST_TYPE NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_CopyByte data_to_word_assign_copybyte_v -/
theorem data_to_word_assign_copybyte_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow (LIST_TYPE NUM) (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))
      assign_CopyByte data_to_word_assign_copybyte_v := by replayed

/- HOL4: (INT --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Const data_to_word_assign_const_v -/
theorem data_to_word_assign_const_v_thm :
    Arrow INT (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))) assign_Const data_to_word_assign_const_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM -->
   LIST_TYPE NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_ConsExtend data_to_word_assign_consextend_v -/
theorem data_to_word_assign_consextend_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow (LIST_TYPE NUM) (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_ConsExtend data_to_word_assign_consextend_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> LIST_TYPE NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Cons
    data_to_word_assign_cons_v -/
theorem data_to_word_assign_cons_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM (Arrow NUM (Arrow NUM (Arrow (LIST_TYPE NUM) (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))) assign_Cons
      data_to_word_assign_cons_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> a --> b -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_ConfigGC data_to_word_assign_configgc_v -/
theorem data_to_word_assign_configgc_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow a (Arrow b (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_ConfigGC data_to_word_assign_configgc_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) -->
   LIST_TYPE CLOSLANG_CONST_PART_TYPE --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Build data_to_word_assign_build_v -/
theorem data_to_word_assign_build_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow (LIST_TYPE CLOSLANG_CONST_PART_TYPE) (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))
      assign_Build data_to_word_assign_build_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> BOOL --> NUM -->
   NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_BoundsCheckByte data_to_word_assign_boundscheckbyte_v -/
theorem data_to_word_assign_boundscheckbyte_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow BOOL (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))))))
      assign_BoundsCheckByte data_to_word_assign_boundscheckbyte_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_BoundsCheckBlock data_to_word_assign_boundscheckblock_v -/
theorem data_to_word_assign_boundscheckblock_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_BoundsCheckBlock data_to_word_assign_boundscheckblock_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_BoundsCheckBit data_to_word_assign_boundscheckbit_v -/
theorem data_to_word_assign_boundscheckbit_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_BoundsCheckBit data_to_word_assign_boundscheckbit_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_BoundsCheckArray data_to_word_assign_boundscheckarray_v -/
theorem data_to_word_assign_boundscheckarray_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_BoundsCheckArray data_to_word_assign_boundscheckarray_v := by replayed

/- HOL4: (NUM --> NUM --> TEST_TYPE --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_BoolTest
    data_to_word_assign_booltest_v -/
theorem data_to_word_assign_booltest_v_thm :
    Arrow NUM (Arrow NUM (Arrow TEST_TYPE (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))))) assign_BoolTest
      data_to_word_assign_booltest_v := by replayed

/- HOL4: (NUM --> NUM --> NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_BoolNot data_to_word_assign_boolnot_v -/
theorem data_to_word_assign_boolnot_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM))) assign_BoolNot data_to_word_assign_boolnot_v := by replayed

/- HOL4: (THUNK_MODE_TYPE --> DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) -->
   NUM --> PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_AllocThunk data_to_word_assign_allocthunk_v -/
theorem data_to_word_assign_allocthunk_v_thm :
    Arrow THUNK_MODE_TYPE
      (Arrow DATA_TO_WORD_CONFIG_TYPE
        (Arrow NUM
          (Arrow NUM
            (Arrow NUM
              (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)) (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_AllocThunk data_to_word_assign_allocthunk_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> NUM --> NUM --> OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) --> NUM --> NUM -->
   PAIR_TYPE WORDLANG_PROG_TYPE NUM) assign_Add data_to_word_assign_add_v -/
theorem data_to_word_assign_add_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE
      (Arrow NUM
        (Arrow NUM
          (Arrow NUM
            (Arrow (OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
              (Arrow NUM (Arrow NUM (PAIR_TYPE WORDLANG_PROG_TYPE NUM)))))))
      assign_Add data_to_word_assign_add_v := by replayed

/- HOL4: (LIST_TYPE b --> (b --> b --> b --> b --> a) --> a --> a) arg4 data_to_word_arg4_v -/
theorem data_to_word_arg4_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (LIST_TYPE b) (Arrow (Arrow b (Arrow b (Arrow b (Arrow b a)))) (Arrow a a)) arg4 data_to_word_arg4_v := by replayed

/- HOL4: (LIST_TYPE b --> (b --> b --> b --> a) --> a --> a) arg3 data_to_word_arg3_v -/
theorem data_to_word_arg3_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (LIST_TYPE b) (Arrow (Arrow b (Arrow b (Arrow b a))) (Arrow a a)) arg3 data_to_word_arg3_v := by replayed

/- HOL4: (LIST_TYPE b --> (b --> b --> a) --> a --> a) arg2 data_to_word_arg2_v -/
theorem data_to_word_arg2_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (LIST_TYPE b) (Arrow (Arrow b (Arrow b a)) (Arrow a a)) arg2 data_to_word_arg2_v := by replayed

/- HOL4: (LIST_TYPE b --> (b --> a) --> a --> a) arg1 data_to_word_arg1_v -/
theorem data_to_word_arg1_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (LIST_TYPE b) (Arrow (Arrow b a) (Arrow a a)) arg1 data_to_word_arg1_v := by replayed

/- HOL4: NUM AppendMainLoop_location data_to_word_appendmainloop_location_v -/
theorem data_to_word_appendmainloop_location_v_thm :
    NUM AppendMainLoop_location data_to_word_appendmainloop_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) AppendMainLoop_code data_to_word_appendmainloop_code_v -/
theorem data_to_word_appendmainloop_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE AppendMainLoop_code data_to_word_appendmainloop_code_v := by replayed

/- HOL4: NUM AppendLenLoop_location data_to_word_appendlenloop_location_v -/
theorem data_to_word_appendlenloop_location_v_thm :
    NUM AppendLenLoop_location data_to_word_appendlenloop_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) AppendLenLoop_code data_to_word_appendlenloop_code_v -/
theorem data_to_word_appendlenloop_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE AppendLenLoop_code data_to_word_appendlenloop_code_v := by replayed

/- HOL4: NUM Append_location data_to_word_append_location_v -/
theorem data_to_word_append_location_v_thm : NUM Append_location data_to_word_append_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) Append_code data_to_word_append_code_v -/
theorem data_to_word_append_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE Append_code data_to_word_append_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> BOOL --> WORD --> WORD --> WORD --> WORDLANG_PROG_TYPE) AnyHeader
    data_to_word_anyheader_v -/
theorem data_to_word_anyheader_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow BOOL (Arrow WORD (Arrow WORD (Arrow WORD WORDLANG_PROG_TYPE)))))
      AnyHeader data_to_word_anyheader_v := by replayed

/- HOL4: NUM AnyArith_location data_to_word_anyarith_location_v -/
theorem data_to_word_anyarith_location_v_thm : NUM AnyArith_location data_to_word_anyarith_location_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> WORDLANG_PROG_TYPE) AnyArith_code data_to_word_anyarith_code_v -/
theorem data_to_word_anyarith_code_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE WORDLANG_PROG_TYPE AnyArith_code data_to_word_anyarith_code_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> SPTREE_SPT_TYPE UNIT_TYPE --> WORDLANG_PROG_TYPE) AllocVar
    data_to_word_allocvar_v -/
theorem data_to_word_allocvar_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) WORDLANG_PROG_TYPE)) AllocVar
      data_to_word_allocvar_v := by replayed

/- HOL4: (NUM --> NUM --> INT) all_ones data_to_word_all_ones_v -/
theorem data_to_word_all_ones_v_thm : Arrow NUM (Arrow NUM INT) all_ones data_to_word_all_ones_v := by replayed

/- HOL4: (NUM --> NUM) adjust_var data_to_word_adjust_var_v -/
theorem data_to_word_adjust_var_v_thm : Arrow NUM NUM adjust_var data_to_word_adjust_var_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE UNIT_TYPE --> PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) adjust_sets
    data_to_word_adjust_sets_v -/
theorem data_to_word_adjust_sets_v_thm :
    Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE)) adjust_sets
      data_to_word_adjust_sets_v := by replayed

/- HOL4: (SPTREE_SPT_TYPE UNIT_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE) adjust_set data_to_word_adjust_set_v -/
theorem data_to_word_adjust_set_v_thm :
    Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (SPTREE_SPT_TYPE UNIT_TYPE) adjust_set data_to_word_adjust_set_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM --> WORDLANG_PROG_TYPE) AddNumSize data_to_word_addnumsize_v -/
theorem data_to_word_addnumsize_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE (Arrow NUM WORDLANG_PROG_TYPE) AddNumSize data_to_word_addnumsize_v := by replayed

/- HOL4: NUM Add_location data_to_word_add_location_v -/
theorem data_to_word_add_location_v_thm : NUM Add_location data_to_word_add_location_v := by replayed

/- HOL4: WORDLANG_PROG_TYPE Add_code data_to_word_add_code_v -/
theorem data_to_word_add_code_v_thm : WORDLANG_PROG_TYPE Add_code data_to_word_add_code_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))) from_data
    backend_from_data_v -/
theorem backend_from_data_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE BACKEND_COMMON_METADATA_TYPE))))
          (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))))
      from_data backend_from_data_v := by replayed

/- HOL4: (NUM --> BOOL) is_exn_tag backend_common_is_exn_tag_v -/
theorem backend_common_is_exn_tag_v_thm : Arrow NUM BOOL is_exn_tag backend_common_is_exn_tag_v := by replayed

end from_dataProg
