import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Encoders.Ag32.Ag32Target
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Prelude.AsmSize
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
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.Ag32Prog
import CakeML.Replay.Ag32Proofs3
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace ag32Prog
open HOL
open AstProg (SHIFT_TYPE)
open ag32 (Encode enc encShift funcT funcT2num instruction reg_immT ri2bits shiftT shiftT2num)
open ag32_target (ag32_bop ag32_cmp ag32_config ag32_enc ag32_encode ag32_encode1 ag32_jump_constant ag32_sh)
open asm (architecture asm asm_config binop cmp)
open ast (shift)
open ml_translator (Arrow BOOL INT LIST_TYPE NUM PAIR_TYPE WORD)
open semanticPrimitives (v)
open std_prelude (OPTION_TYPE SUM_TYPE)

/- HOL4: (AG32_SHIFTT_TYPE --> NUM) shiftT2num shiftt2num_v -/
theorem shiftt2num_v_thm : Arrow AG32_SHIFTT_TYPE NUM shiftT2num shiftt2num_v := by replayed

/- HOL4: (AG32_REG_IMMT_TYPE --> WORD) ri2bits ri2bits_v -/
theorem ri2bits_v_thm : Arrow AG32_REG_IMMT_TYPE WORD ri2bits ri2bits_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE --> INT --> BOOL) asm_config_valid_imm
    recordtypeasm_configseldefvalid_imm_v -/
theorem recordtypeasm_configseldefvalid_imm_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE (Arrow (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE) (Arrow INT BOOL)) asm_config.valid_imm
      recordtypeasm_configseldefvalid_imm_v := by replayed

/- HOL4: (((SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE --> INT --> BOOL) --> SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE --> INT --> BOOL) -->
   ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) valid_imm_fupd recordtypeasm_configseldefvalid_imm_fupd_v -/
theorem recordtypeasm_configseldefvalid_imm_fupd_v_thm :
    Arrow
      (Arrow (Arrow (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE) (Arrow INT BOOL))
        (Arrow (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE) (Arrow INT BOOL)))
      (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with valid_imm := x (asm_config.valid_imm x_1) }) recordtypeasm_configseldefvalid_imm_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BOOL) asm_config_two_reg_arith recordtypeasm_configseldeftwo_reg_arith_v -/
theorem recordtypeasm_configseldeftwo_reg_arith_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE BOOL asm_config.two_reg_arith recordtypeasm_configseldeftwo_reg_arith_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) two_reg_arith_fupd
    recordtypeasm_configseldeftwo_reg_arith_fupd_v -/
theorem recordtypeasm_configseldeftwo_reg_arith_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with two_reg_arith := x (asm_config.two_reg_arith x_1) })
      recordtypeasm_configseldeftwo_reg_arith_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> NUM) asm_config_reg_count recordtypeasm_configseldefreg_count_v -/
theorem recordtypeasm_configseldefreg_count_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE NUM asm_config.reg_count recordtypeasm_configseldefreg_count_v := by replayed

/- HOL4: ((NUM --> NUM) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) reg_count_fupd
    recordtypeasm_configseldefreg_count_fupd_v -/
theorem recordtypeasm_configseldefreg_count_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with reg_count := x (asm_config.reg_count x_1) }) recordtypeasm_configseldefreg_count_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> PAIR_TYPE INT INT) asm_config_loc_offset recordtypeasm_configseldefloc_offset_v -/
theorem recordtypeasm_configseldefloc_offset_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE (PAIR_TYPE INT INT) asm_config.loc_offset recordtypeasm_configseldefloc_offset_v := by replayed

/- HOL4: ((PAIR_TYPE INT INT --> PAIR_TYPE INT INT) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) loc_offset_fupd
    recordtypeasm_configseldefloc_offset_fupd_v -/
theorem recordtypeasm_configseldefloc_offset_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE INT INT) (PAIR_TYPE INT INT)) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with loc_offset := x (asm_config.loc_offset x_1) }) recordtypeasm_configseldefloc_offset_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> OPTION_TYPE NUM) asm_config_link_reg recordtypeasm_configseldeflink_reg_v -/
theorem recordtypeasm_configseldeflink_reg_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE (OPTION_TYPE NUM) asm_config.link_reg recordtypeasm_configseldeflink_reg_v := by replayed

/- HOL4: ((OPTION_TYPE NUM --> OPTION_TYPE NUM) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) link_reg_fupd
    recordtypeasm_configseldeflink_reg_fupd_v -/
theorem recordtypeasm_configseldeflink_reg_fupd_v_thm :
    Arrow (Arrow (OPTION_TYPE NUM) (OPTION_TYPE NUM)) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with link_reg := x (asm_config.link_reg x_1) }) recordtypeasm_configseldeflink_reg_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> PAIR_TYPE INT INT) asm_config_jump_offset recordtypeasm_configseldefjump_offset_v -/
theorem recordtypeasm_configseldefjump_offset_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE (PAIR_TYPE INT INT) asm_config.jump_offset recordtypeasm_configseldefjump_offset_v := by replayed

/- HOL4: ((PAIR_TYPE INT INT --> PAIR_TYPE INT INT) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) jump_offset_fupd
    recordtypeasm_configseldefjump_offset_fupd_v -/
theorem recordtypeasm_configseldefjump_offset_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE INT INT) (PAIR_TYPE INT INT)) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with jump_offset := x (asm_config.jump_offset x_1) })
      recordtypeasm_configseldefjump_offset_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> ASM_ARCHITECTURE_TYPE) asm_config_ISA recordtypeasm_configseldefisa_v -/
theorem recordtypeasm_configseldefisa_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE ASM_ARCHITECTURE_TYPE asm_config.ISA recordtypeasm_configseldefisa_v := by replayed

/- HOL4: ((ASM_ARCHITECTURE_TYPE --> ASM_ARCHITECTURE_TYPE) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) ISA_fupd
    recordtypeasm_configseldefisa_fupd_v -/
theorem recordtypeasm_configseldefisa_fupd_v_thm :
    Arrow (Arrow ASM_ARCHITECTURE_TYPE ASM_ARCHITECTURE_TYPE) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with ISA := x (asm_config.ISA x_1) }) recordtypeasm_configseldefisa_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> PAIR_TYPE INT INT) asm_config_hw_offset recordtypeasm_configseldefhw_offset_v -/
theorem recordtypeasm_configseldefhw_offset_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE (PAIR_TYPE INT INT) asm_config.hw_offset recordtypeasm_configseldefhw_offset_v := by replayed

/- HOL4: ((PAIR_TYPE INT INT --> PAIR_TYPE INT INT) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) hw_offset_fupd
    recordtypeasm_configseldefhw_offset_fupd_v -/
theorem recordtypeasm_configseldefhw_offset_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE INT INT) (PAIR_TYPE INT INT)) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with hw_offset := x (asm_config.hw_offset x_1) }) recordtypeasm_configseldefhw_offset_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> NUM) asm_config_fp_reg_count recordtypeasm_configseldeffp_reg_count_v -/
theorem recordtypeasm_configseldeffp_reg_count_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE NUM asm_config.fp_reg_count recordtypeasm_configseldeffp_reg_count_v := by replayed

/- HOL4: ((NUM --> NUM) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) fp_reg_count_fupd
    recordtypeasm_configseldeffp_reg_count_fupd_v -/
theorem recordtypeasm_configseldeffp_reg_count_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with fp_reg_count := x (asm_config.fp_reg_count x_1) })
      recordtypeasm_configseldeffp_reg_count_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> ASM_ASM_TYPE --> LIST_TYPE WORD8) asm_config_encode recordtypeasm_configseldefencode_v -/
theorem recordtypeasm_configseldefencode_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE (Arrow ASM_ASM_TYPE (LIST_TYPE WORD)) asm_config.encode recordtypeasm_configseldefencode_v := by replayed

/- HOL4: (((ASM_ASM_TYPE --> LIST_TYPE WORD8) --> ASM_ASM_TYPE --> LIST_TYPE WORD8) --> ASM_ASM_CONFIG_TYPE -->
   ASM_ASM_CONFIG_TYPE) encode_fupd recordtypeasm_configseldefencode_fupd_v -/
theorem recordtypeasm_configseldefencode_fupd_v_thm :
    Arrow (Arrow (Arrow ASM_ASM_TYPE (LIST_TYPE WORD)) (Arrow ASM_ASM_TYPE (LIST_TYPE WORD)))
      (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE) (fun x x_1 => { x_1 with encode := x (asm_config.encode x_1) })
      recordtypeasm_configseldefencode_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> NUM) asm_config_code_alignment recordtypeasm_configseldefcode_alignment_v -/
theorem recordtypeasm_configseldefcode_alignment_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE NUM asm_config.code_alignment recordtypeasm_configseldefcode_alignment_v := by replayed

/- HOL4: ((NUM --> NUM) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) code_alignment_fupd
    recordtypeasm_configseldefcode_alignment_fupd_v -/
theorem recordtypeasm_configseldefcode_alignment_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with code_alignment := x (asm_config.code_alignment x_1) })
      recordtypeasm_configseldefcode_alignment_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> PAIR_TYPE INT INT) asm_config_cjump_offset recordtypeasm_configseldefcjump_offset_v -/
theorem recordtypeasm_configseldefcjump_offset_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE (PAIR_TYPE INT INT) asm_config.cjump_offset recordtypeasm_configseldefcjump_offset_v := by replayed

/- HOL4: ((PAIR_TYPE INT INT --> PAIR_TYPE INT INT) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) cjump_offset_fupd
    recordtypeasm_configseldefcjump_offset_fupd_v -/
theorem recordtypeasm_configseldefcjump_offset_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE INT INT) (PAIR_TYPE INT INT)) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with cjump_offset := x (asm_config.cjump_offset x_1) })
      recordtypeasm_configseldefcjump_offset_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> PAIR_TYPE INT INT) asm_config_byte_offset recordtypeasm_configseldefbyte_offset_v -/
theorem recordtypeasm_configseldefbyte_offset_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE (PAIR_TYPE INT INT) asm_config.byte_offset recordtypeasm_configseldefbyte_offset_v := by replayed

/- HOL4: ((PAIR_TYPE INT INT --> PAIR_TYPE INT INT) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) byte_offset_fupd
    recordtypeasm_configseldefbyte_offset_fupd_v -/
theorem recordtypeasm_configseldefbyte_offset_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE INT INT) (PAIR_TYPE INT INT)) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with byte_offset := x (asm_config.byte_offset x_1) })
      recordtypeasm_configseldefbyte_offset_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BOOL) asm_config_big_endian recordtypeasm_configseldefbig_endian_v -/
theorem recordtypeasm_configseldefbig_endian_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE BOOL asm_config.big_endian recordtypeasm_configseldefbig_endian_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) big_endian_fupd
    recordtypeasm_configseldefbig_endian_fupd_v -/
theorem recordtypeasm_configseldefbig_endian_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with big_endian := x (asm_config.big_endian x_1) }) recordtypeasm_configseldefbig_endian_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> LIST_TYPE NUM) asm_config_avoid_regs recordtypeasm_configseldefavoid_regs_v -/
theorem recordtypeasm_configseldefavoid_regs_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE (LIST_TYPE NUM) asm_config.avoid_regs recordtypeasm_configseldefavoid_regs_v := by replayed

/- HOL4: ((LIST_TYPE NUM --> LIST_TYPE NUM) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) avoid_regs_fupd
    recordtypeasm_configseldefavoid_regs_fupd_v -/
theorem recordtypeasm_configseldefavoid_regs_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with avoid_regs := x (asm_config.avoid_regs x_1) }) recordtypeasm_configseldefavoid_regs_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> PAIR_TYPE INT INT) asm_config_addr_offset recordtypeasm_configseldefaddr_offset_v -/
theorem recordtypeasm_configseldefaddr_offset_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE (PAIR_TYPE INT INT) asm_config.addr_offset recordtypeasm_configseldefaddr_offset_v := by replayed

/- HOL4: ((PAIR_TYPE INT INT --> PAIR_TYPE INT INT) --> ASM_ASM_CONFIG_TYPE --> ASM_ASM_CONFIG_TYPE) addr_offset_fupd
    recordtypeasm_configseldefaddr_offset_fupd_v -/
theorem recordtypeasm_configseldefaddr_offset_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE INT INT) (PAIR_TYPE INT INT)) (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE)
      (fun x x_1 => { x_1 with addr_offset := x (asm_config.addr_offset x_1) })
      recordtypeasm_configseldefaddr_offset_fupd_v := by replayed

/- HOL4: (AG32_FUNCT_TYPE --> NUM) funcT2num funct2num_v -/
theorem funct2num_v_thm : Arrow AG32_FUNCT_TYPE NUM funcT2num funct2num_v := by replayed

/- HOL4: (PAIR_TYPE AG32_SHIFTT_TYPE
     (PAIR_TYPE AG32_REG_IMMT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE WORD))) --> WORD)
    encShift encshift_v -/
theorem encshift_v_thm :
    Arrow
      (PAIR_TYPE AG32_SHIFTT_TYPE
        (PAIR_TYPE AG32_REG_IMMT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE WORD))))
      WORD encShift encshift_v := by replayed

/- HOL4: (AG32_INSTRUCTION_TYPE --> WORD) Encode encode_v -/
theorem encode_v_thm : Arrow AG32_INSTRUCTION_TYPE WORD Encode encode_v := by replayed

/- HOL4: (PAIR_TYPE AG32_FUNCT_TYPE
     (PAIR_TYPE AG32_REG_IMMT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE WORD))) --> WORD) enc
    enc_v -/
theorem enc_v_thm :
    Arrow
      (PAIR_TYPE AG32_FUNCT_TYPE
        (PAIR_TYPE AG32_REG_IMMT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE WORD))))
      WORD enc enc_v := by replayed

/- HOL4: (SHIFT_TYPE --> AG32_SHIFTT_TYPE) ag32_sh ag32_sh_v -/
theorem ag32_sh_v_thm : Arrow SHIFT_TYPE AG32_SHIFTT_TYPE ag32_sh ag32_sh_v := by replayed

/- HOL4: (PAIR_TYPE WORD (PAIR_TYPE WORD BOOL) --> LIST_TYPE AG32_INSTRUCTION_TYPE) ag32_jump_constant ag32_jump_constant_v -/
theorem ag32_jump_constant_v_thm :
    Arrow (PAIR_TYPE WORD (PAIR_TYPE WORD BOOL)) (LIST_TYPE AG32_INSTRUCTION_TYPE) ag32_jump_constant ag32_jump_constant_v := by replayed

/- HOL4: (LIST_TYPE AG32_INSTRUCTION_TYPE --> LIST_TYPE WORD8) ag32_encode ag32_encode_v -/
theorem ag32_encode_v_thm :
    Arrow (LIST_TYPE AG32_INSTRUCTION_TYPE) (LIST_TYPE WORD) ag32_encode ag32_encode_v := by replayed

/- HOL4: (AG32_INSTRUCTION_TYPE --> LIST_TYPE WORD8) ag32_encode1 ag32_encode1_v -/
theorem ag32_encode1_v_thm : Arrow AG32_INSTRUCTION_TYPE (LIST_TYPE WORD) ag32_encode1 ag32_encode1_v := by replayed

/- HOL4: (ASM_ASM_TYPE --> LIST_TYPE WORD8) ag32_enc ag32_enc_v -/
theorem ag32_enc_v_thm : Arrow ASM_ASM_TYPE (LIST_TYPE WORD) ag32_enc ag32_enc_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) ag32_enc_Mem_Store ag32_enc_mem_store_v -/
theorem ag32_enc_mem_store_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) ag32_enc_Mem_Store ag32_enc_mem_store_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) ag32_enc_Mem_Store8 ag32_enc_mem_store8_v -/
theorem ag32_enc_mem_store8_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) ag32_enc_Mem_Store8 ag32_enc_mem_store8_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) ag32_enc_Mem_Store32 ag32_enc_mem_store32_v -/
theorem ag32_enc_mem_store32_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) ag32_enc_Mem_Store32 ag32_enc_mem_store32_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) ag32_enc_Mem_Store16 ag32_enc_mem_store16_v -/
theorem ag32_enc_mem_store16_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) ag32_enc_Mem_Store16 ag32_enc_mem_store16_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) ag32_enc_Mem_Load ag32_enc_mem_load_v -/
theorem ag32_enc_mem_load_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) ag32_enc_Mem_Load ag32_enc_mem_load_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) ag32_enc_Mem_Load8 ag32_enc_mem_load8_v -/
theorem ag32_enc_mem_load8_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) ag32_enc_Mem_Load8 ag32_enc_mem_load8_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) ag32_enc_Mem_Load32 ag32_enc_mem_load32_v -/
theorem ag32_enc_mem_load32_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) ag32_enc_Mem_Load32 ag32_enc_mem_load32_v := by replayed

/- HOL4: (NUM --> NUM --> INT --> LIST_TYPE WORD8) ag32_enc_Mem_Load16 ag32_enc_mem_load16_v -/
theorem ag32_enc_mem_load16_v_thm :
    Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD))) ag32_enc_Mem_Load16 ag32_enc_mem_load16_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) ag32_enc_Loc ag32_enc_loc_v -/
theorem ag32_enc_loc_v_thm : Arrow NUM (Arrow INT (LIST_TYPE WORD)) ag32_enc_Loc ag32_enc_loc_v := by replayed

/- HOL4: (ASM_CMP_TYPE --> NUM --> NUM --> INT --> LIST_TYPE WORD8) ag32_enc_JumpCmp_Reg ag32_enc_jumpcmp_reg_v -/
theorem ag32_enc_jumpcmp_reg_v_thm :
    Arrow ASM_CMP_TYPE (Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD)))) ag32_enc_JumpCmp_Reg ag32_enc_jumpcmp_reg_v := by replayed

/- HOL4: (ASM_CMP_TYPE --> NUM --> INT --> INT --> LIST_TYPE WORD8) ag32_enc_JumpCmp_Imm ag32_enc_jumpcmp_imm_v -/
theorem ag32_enc_jumpcmp_imm_v_thm :
    Arrow ASM_CMP_TYPE (Arrow NUM (Arrow INT (Arrow INT (LIST_TYPE WORD)))) ag32_enc_JumpCmp_Imm ag32_enc_jumpcmp_imm_v := by replayed

/- HOL4: (NUM --> INT --> LIST_TYPE WORD8) ag32_enc_Const ag32_enc_const_v -/
theorem ag32_enc_const_v_thm : Arrow NUM (Arrow INT (LIST_TYPE WORD)) ag32_enc_Const ag32_enc_const_v := by replayed

/- HOL4: (ASM_BINOP_TYPE --> NUM --> NUM --> INT --> LIST_TYPE WORD8) ag32_enc_Binop_Imm ag32_enc_binop_imm_v -/
theorem ag32_enc_binop_imm_v_thm :
    Arrow ASM_BINOP_TYPE (Arrow NUM (Arrow NUM (Arrow INT (LIST_TYPE WORD)))) ag32_enc_Binop_Imm ag32_enc_binop_imm_v := by replayed

/- HOL4: ASM_ASM_CONFIG_TYPE ag32_config ag32_config_v -/
theorem ag32_config_v_thm : ASM_ASM_CONFIG_TYPE ag32_config ag32_config_v := by replayed

/- HOL4: (ASM_CMP_TYPE --> AG32_FUNCT_TYPE) ag32_cmp ag32_cmp_v -/
theorem ag32_cmp_v_thm : Arrow ASM_CMP_TYPE AG32_FUNCT_TYPE ag32_cmp ag32_cmp_v := by replayed

/- HOL4: (ASM_BINOP_TYPE --> AG32_FUNCT_TYPE) ag32_bop ag32_bop_v -/
theorem ag32_bop_v_thm : Arrow ASM_BINOP_TYPE AG32_FUNCT_TYPE ag32_bop ag32_bop_v := by replayed

end ag32Prog
