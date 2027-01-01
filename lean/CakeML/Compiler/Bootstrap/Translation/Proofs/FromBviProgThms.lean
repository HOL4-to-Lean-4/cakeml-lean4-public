import CakeML.Basis.ListProgSaved
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Bvi
import CakeML.Compiler.Backend.BviToData
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Compiler.Backend.DataLive
import CakeML.Compiler.Backend.DataSimp
import CakeML.Compiler.Backend.DataSpace
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Misc.Misc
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
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBviProg
import CakeML.Replay.FromBviProofs15
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace from_bviProg
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open backend (config from_bvi)
open backend_common (list_delete metadata)
open bvi (exp)
open bvi_to_data (compile_exp compile_part compile_prog iAssign optimise)
open closLang (const_part op)
open dataLang (mk_ticks op_requires_names op_space_reset prog)
open data_live (is_pure)
open data_simp (pSeq simp)
open data_space (num_size op_space_req pMakeSpace part_space_req space)
open explorerProg (BACKEND_COMMON_METADATA_TYPE BVI_EXP_TYPE CLOSLANG_CONST_PART_TYPE CLOSLANG_OP_TYPE DATALANG_PROG_TYPE)
open from_labProg (BACKEND_CONFIG_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open misc (any_el)
open ml_translator (Arrow BOOL LIST_TYPE NUM PAIR_TYPE UNIT_TYPE WORD)
open semanticPrimitives (v)
open std_prelude (OPTION_TYPE SUM_TYPE)

/- HOL4: (NUM --> LIST_TYPE a --> a --> a) any_el misc_any_el_v -/
theorem misc_any_el_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE a) (Arrow a a)) any_el misc_any_el_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BOOL) op_space_reset datalang_op_space_reset_v -/
theorem datalang_op_space_reset_v_thm : Arrow CLOSLANG_OP_TYPE BOOL op_space_reset datalang_op_space_reset_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BOOL) op_requires_names datalang_op_requires_names_v -/
theorem datalang_op_requires_names_v_thm :
    Arrow CLOSLANG_OP_TYPE BOOL op_requires_names datalang_op_requires_names_v := by replayed

/- HOL4: (NUM --> DATALANG_PROG_TYPE --> DATALANG_PROG_TYPE) mk_ticks datalang_mk_ticks_v -/
theorem datalang_mk_ticks_v_thm :
    Arrow NUM (Arrow DATALANG_PROG_TYPE DATALANG_PROG_TYPE) mk_ticks datalang_mk_ticks_v := by replayed

/- HOL4: (DATALANG_PROG_TYPE -->
   SUM_TYPE DATALANG_PROG_TYPE (PAIR_TYPE NUM (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) DATALANG_PROG_TYPE))) space
    data_space_space_v -/
theorem data_space_space_v_thm :
    Arrow DATALANG_PROG_TYPE
      (SUM_TYPE DATALANG_PROG_TYPE (PAIR_TYPE NUM (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) DATALANG_PROG_TYPE))) space
      data_space_space_v := by replayed

/- HOL4: (SUM_TYPE DATALANG_PROG_TYPE (PAIR_TYPE NUM (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) DATALANG_PROG_TYPE)) -->
   DATALANG_PROG_TYPE) pMakeSpace data_space_pmakespace_v -/
theorem data_space_pmakespace_v_thm :
    Arrow (SUM_TYPE DATALANG_PROG_TYPE (PAIR_TYPE NUM (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) DATALANG_PROG_TYPE)))
      DATALANG_PROG_TYPE pMakeSpace data_space_pmakespace_v := by replayed

/- HOL4: (CLOSLANG_CONST_PART_TYPE --> NUM) part_space_req data_space_part_space_req_v -/
theorem data_space_part_space_req_v_thm :
    Arrow CLOSLANG_CONST_PART_TYPE NUM part_space_req data_space_part_space_req_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> NUM --> NUM) op_space_req data_space_op_space_req_v -/
theorem data_space_op_space_req_v_thm :
    Arrow CLOSLANG_OP_TYPE (Arrow NUM NUM) op_space_req data_space_op_space_req_v := by replayed

/- HOL4: (NUM --> NUM) num_size data_space_num_size_v -/
theorem data_space_num_size_v_thm : Arrow NUM NUM num_size data_space_num_size_v := by replayed

/- HOL4: (DATALANG_PROG_TYPE --> DATALANG_PROG_TYPE) compile data_space_compile_v -/
theorem data_space_compile_v_thm :
    Arrow DATALANG_PROG_TYPE DATALANG_PROG_TYPE data_space.compile data_space_compile_v := by replayed

/- HOL4: (DATALANG_PROG_TYPE --> DATALANG_PROG_TYPE --> DATALANG_PROG_TYPE) simp data_simp_simp_v -/
theorem data_simp_simp_v_thm :
    Arrow DATALANG_PROG_TYPE (Arrow DATALANG_PROG_TYPE DATALANG_PROG_TYPE) simp data_simp_simp_v := by replayed

/- HOL4: (DATALANG_PROG_TYPE --> DATALANG_PROG_TYPE --> DATALANG_PROG_TYPE) pSeq data_simp_pseq_v -/
theorem data_simp_pseq_v_thm :
    Arrow DATALANG_PROG_TYPE (Arrow DATALANG_PROG_TYPE DATALANG_PROG_TYPE) pSeq data_simp_pseq_v := by replayed

/- HOL4: (CLOSLANG_OP_TYPE --> BOOL) is_pure data_live_is_pure_v -/
theorem data_live_is_pure_v_thm : Arrow CLOSLANG_OP_TYPE BOOL is_pure data_live_is_pure_v := by replayed

/- HOL4: (DATALANG_PROG_TYPE --> SPTREE_SPT_TYPE UNIT_TYPE --> PAIR_TYPE DATALANG_PROG_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))
    compile data_live_compile_v -/
theorem data_live_compile_v_thm :
    Arrow DATALANG_PROG_TYPE
      (Arrow (SPTREE_SPT_TYPE UNIT_TYPE) (PAIR_TYPE DATALANG_PROG_TYPE (SPTREE_SPT_TYPE UNIT_TYPE))) data_live.compile
      data_live_compile_v := by replayed

/- HOL4: (DATALANG_PROG_TYPE --> DATALANG_PROG_TYPE) optimise bvi_to_data_optimise_v -/
theorem bvi_to_data_optimise_v_thm :
    Arrow DATALANG_PROG_TYPE DATALANG_PROG_TYPE optimise bvi_to_data_optimise_v := by replayed

/- HOL4: (NUM --> CLOSLANG_OP_TYPE --> LIST_TYPE NUM --> LIST_TYPE NUM --> LIST_TYPE NUM --> DATALANG_PROG_TYPE) iAssign
    bvi_to_data_iassign_v -/
theorem bvi_to_data_iassign_v_thm :
    Arrow NUM
      (Arrow CLOSLANG_OP_TYPE (Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) (Arrow (LIST_TYPE NUM) DATALANG_PROG_TYPE))))
      iAssign bvi_to_data_iassign_v := by replayed

/- HOL4: (NUM --> LIST_TYPE NUM --> BOOL --> LIST_TYPE NUM --> LIST_TYPE BVI_EXP_TYPE -->
   PAIR_TYPE DATALANG_PROG_TYPE (PAIR_TYPE (LIST_TYPE NUM) NUM)) compile bvi_to_data_compile_v -/
theorem bvi_to_data_compile_v_thm :
    Arrow NUM
      (Arrow (LIST_TYPE NUM)
        (Arrow BOOL
          (Arrow (LIST_TYPE NUM)
            (Arrow (LIST_TYPE BVI_EXP_TYPE) (PAIR_TYPE DATALANG_PROG_TYPE (PAIR_TYPE (LIST_TYPE NUM) NUM))))))
      bvi_to_data.compile bvi_to_data_compile_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))) -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE a)))) compile_prog bvi_to_data_compile_prog_v -/
theorem bvi_to_data_compile_prog_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a))))
      (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE a)))) compile_prog bvi_to_data_compile_prog_v := by replayed

/- HOL4: (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a)) -->
   PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE a))) compile_part bvi_to_data_compile_part_v -/
theorem bvi_to_data_compile_part_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE a)))
      (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE DATALANG_PROG_TYPE a))) compile_part bvi_to_data_compile_part_v := by replayed

/- HOL4: (NUM --> BVI_EXP_TYPE --> DATALANG_PROG_TYPE) compile_exp bvi_to_data_compile_exp_v -/
theorem bvi_to_data_compile_exp_v_thm :
    Arrow NUM (Arrow BVI_EXP_TYPE DATALANG_PROG_TYPE) compile_exp bvi_to_data_compile_exp_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE -->
   LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))) -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))) from_bvi
    backend_from_bvi_v -/
theorem backend_from_bvi_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE BVI_EXP_TYPE BACKEND_COMMON_METADATA_TYPE))))
          (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))))
      from_bvi backend_from_bvi_v := by replayed

/- HOL4: (LIST_TYPE NUM --> SPTREE_SPT_TYPE a --> SPTREE_SPT_TYPE a) list_delete backend_common_list_delete_v -/
theorem backend_common_list_delete_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE NUM) (Arrow (SPTREE_SPT_TYPE a) (SPTREE_SPT_TYPE a)) list_delete backend_common_list_delete_v := by replayed

end from_bviProg
