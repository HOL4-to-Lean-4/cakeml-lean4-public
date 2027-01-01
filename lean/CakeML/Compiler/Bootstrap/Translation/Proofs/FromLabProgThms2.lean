import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Characteristic.CfFFIType
import CakeML.Characteristic.CfFFITypeExtras
import CakeML.Characteristic.CfHeapsBase
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.DisplayLang
import CakeML.Compiler.Backend.FlatPattern
import CakeML.Compiler.Backend.LabFilter
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Backend.PresLang
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Backend.WordToWord
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.MonadicEnc.MonadicEnc
import CakeML.Compiler.Encoders.MonadicEnc.MonadicEnc64
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Misc.Misc
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BackendRecordSizes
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
import CakeML.Prelude.InferenceSizes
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
import CakeML.Prelude.SetSep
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
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Translator.Monadic.MlMonadTranslatorBase
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg2
import CakeML.Replay.FromLabProofs11
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace from_labProg
open HOL
open AstProg (SHIFT_TYPE)
open ag32Prog (ASM_ADDR_TYPE ASM_ARCHITECTURE_TYPE ASM_ARITH_TYPE ASM_ASM_CONFIG_TYPE ASM_ASM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE ASM_FP_TYPE ASM_INST_TYPE ASM_MEMOP_TYPE ASM_REG_IMM_TYPE)
open asm (addr arch_bytes arch_shift arch_width arch_width_bits arch_wordsize architecture arith arith_ok asm asm_config asm_ok binop cmp cmp_ok fp fp_ok fp_reg_ok inst inst_ok int_offset_ok memop offset_ok reg_imm reg_imm_ok reg_ok)
open ast (Alength App Asub Aupdate Con Handle Ident Pcon Pvar Raise op pat shift)
open backend (attach_bitmaps from_lab)
open cfFFIType (ffi)
open cfHeapsBase (ffi_result heap_part)
open clos_known (val_approx)
open data_to_word (gc_kind)
open displayLang (sExp)
open explorerProg (BVI_EXP_TYPE BVL_EXP_TYPE CLOSLANG_EXP_TYPE DISPLAYLANG_SEXP_TYPE)
open ffi (ffiname shmem_op)
open hol_baseProg (SPTREE_SPT_TYPE)
open labLang (asm_or_shmem asm_with_lab lab line sec)
open lab_filter (filter_skip not_skip)
open lab_to_target (add_nop compile compile_lab compile_shmem compute_labels_alt enc_lines_again enc_secs_again ffi_offset find_ffi_names find_pos get_ffi_index get_jump_offset get_label get_memop_info get_shmem_info get_symbols get_zero_labs_acc lab_inst line_bytes line_get_zero_labs_acc line_ok_light lines_upd_lab_len list_add_if_fresh pad_bytes pad_code pad_section prog_to_bytes remove_labels_loop sec_get_zero_labs_acc sec_length sec_ok_light section_labels shmem_info_num upd_lab_len zero_labs_acc_exist zero_labs_acc_of)
open misc (find_index list_subset)
open ml_monadBase (M_failure exc)
open ml_monad_translator (EvalM MONAD write_list)
open ml_monad_translatorBase (ARRAY_REL)
open ml_prog (lookup_cons)
open ml_translator (Arrow BOOL CHAR CONTAINER Eval INT LIST_TYPE NUM PAIR_TYPE PRECONDITION STRING_TYPE UNIT_TYPE WORD)
open mlstring (implode mlstring)
open monadic_enc (hash_arith hash_asm hash_binop hash_cmp hash_fp hash_inst hash_memop hash_reg_imm hash_shift)
open monadic_enc64 (enc_secs_64 enc_secs_64_aux enc_state_64 handle_Fail handle_Subscript hash_tab_64_length hash_tab_64_sub ienc_state_64 raise_Fail raise_Subscript state_exn_64 update_hash_tab_64)
open presLang (asm_addr_to_display asm_arith_to_display asm_asm_to_display asm_binop_to_display asm_cmp_to_display asm_fp_to_display asm_inst_to_display asm_memop_to_display asm_reg_imm_to_display item_with_word lab_asm_to_display lab_fun_to_display lab_line_to_display num_to_hex tap_config word_to_display)
open semanticPrimitives (ExnStamp result sem_env stamp v)
open set_sep (STAR emp)
open source_to_flat (environment environment_store next_indices var_name)
open sptree (foldi lrnext toAList)
open std_prelude (OPTION_TYPE SUM_TYPE)

/- HOL4: ((NUM --> NUM) --> FLAT_PATTERN_CONFIG_TYPE --> FLAT_PATTERN_CONFIG_TYPE) pat_heuristic_fupd
    flat_pattern_recordtypeconfigseldefpat_heuristic_fupd_v -/
theorem flat_pattern_recordtypeconfigseldefpat_heuristic_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow FLAT_PATTERN_CONFIG_TYPE FLAT_PATTERN_CONFIG_TYPE)
      (fun x x_1 => { pat_heuristic := x (flat_pattern.config.pat_heuristic x_1) })
      flat_pattern_recordtypeconfigseldefpat_heuristic_fupd_v := by replayed

/- HOL4: ∀a H.
    lookup_cons $var$(%%monadic_enc64%%state_exn_64%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
    EvalM ro env st (Raise (Con (SOME $var$(%%monadic_enc64%%state_exn_64%%Subscript%%)) []))
      (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE raise_Subscript) H -/
theorem EvalM_raise_Subscript {α δ : Type} [Nonempty α] [Nonempty δ] («%%monadic_enc64%%state_exn_64%%Subscript%%» : «namespace».id mlstring mlstring) (env : sem_env v) (ro : Prop) (st : enc_state_64) (a : α → v → Prop) (H : (enc_state_64 → (heap_part → Prop) → Prop) ×
  (δ → fmap mlstring ffi) ×
    List (List mlstring × (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi)))) :
    lookup_cons «%%monadic_enc64%%state_exn_64%%Subscript%%» env = some (0, ExnStamp 3) →
      EvalM ro env st (Raise (Con (some «%%monadic_enc64%%state_exn_64%%Subscript%%») []))
        (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE raise_Subscript) H := by replayed

/- HOL4: ∀e1 _expr1 a H.
    lookup_cons $var$(%%monadic_enc64%%state_exn_64%%Fail%%) env = SOME (1,ExnStamp 14) ⇒
    Eval env _expr1 (LIST_TYPE CHAR e1) ⇒
    EvalM ro env st (Raise (Con (SOME $var$(%%monadic_enc64%%state_exn_64%%Fail%%)) [_expr1]))
      (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE (raise_Fail e1)) H -/
theorem EvalM_raise_Fail {α δ : Type} [Nonempty α] [Nonempty δ] («%%monadic_enc64%%state_exn_64%%Fail%%» : «namespace».id mlstring mlstring) (env : sem_env v) (ro : Prop) (st : enc_state_64) (e1 : List char) (_expr1 : ast.exp) (a : α → v → Prop) (H : (enc_state_64 → (heap_part → Prop) → Prop) ×
  (δ → fmap mlstring ffi) ×
    List (List mlstring × (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi)))) :
    lookup_cons «%%monadic_enc64%%state_exn_64%%Fail%%» env = some (1, ExnStamp 14) →
      Eval env _expr1 (LIST_TYPE CHAR e1) →
        EvalM ro env st (Raise (Con (some «%%monadic_enc64%%state_exn_64%%Fail%%») [_expr1]))
          (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE (raise_Fail e1)) H := by replayed

/- HOL4: ∀bind_names a H.
    ALL_DISTINCT bind_names ⇒
    bind_names = [] ⇒
    lookup_cons $var$(%%monadic_enc64%%state_exn_64%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
    (a1 ⇒ EvalM ro env st exp1 (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE x1) H) ⇒
    (∀st'.
       a2 st' ⇒ EvalM ro (write_list [] [] env) st' exp2 (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE (λstate. x2 state)) H) ⇒
    (∀st'. a1 ∧ (CONTAINER (x1 st = (M_failure Subscript,st')) ⇒ a2 st')) ⇒
    EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%monadic_enc64%%state_exn_64%%Subscript%%)) [],exp2)])
      (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE (handle_Subscript x1 x2)) H -/
theorem EvalM_handle_Subscript {α δ : Type} [Nonempty α] [Nonempty δ] («%%monadic_enc64%%state_exn_64%%Subscript%%» : «namespace».id mlstring mlstring) (env : sem_env v) (a1 : Prop) (ro : Prop) (st : enc_state_64) (exp1 : ast.exp) (x1 : enc_state_64 → exc α state_exn_64 × enc_state_64) (a2 : enc_state_64 → Prop) (exp2 : ast.exp) (x2 : enc_state_64 → exc α state_exn_64 × enc_state_64) (bind_names : List mlstring) (a : α → v → Prop) (H : (enc_state_64 → (heap_part → Prop) → Prop) ×
  (δ → fmap mlstring ffi) ×
    List (List mlstring × (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi)))) :
    ALL_DISTINCT bind_names →
      bind_names = [] →
        lookup_cons «%%monadic_enc64%%state_exn_64%%Subscript%%» env = some (0, ExnStamp 3) →
          (a1 → EvalM ro env st exp1 (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE x1) H) →
            (∀ (st' : enc_state_64),
                a2 st' →
                  EvalM ro (write_list [] [] env) st' exp2 (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE fun state => x2 state)
                    H) →
              (∀ (st' : enc_state_64), a1 ∧ (CONTAINER (x1 st = (M_failure state_exn_64.Subscript, st')) → a2 st')) →
                EvalM ro env st (Handle exp1 [(Pcon (some «%%monadic_enc64%%state_exn_64%%Subscript%%») [], exp2)])
                  (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE (handle_Subscript x1 x2)) H := by replayed

/- HOL4: ∀bind_names a H.
    ALL_DISTINCT bind_names ⇒
    LENGTH bind_names = 1 ⇒
    lookup_cons $var$(%%monadic_enc64%%state_exn_64%%Fail%%) env = SOME (1,ExnStamp 14) ⇒
    (a1 ⇒ EvalM ro env st exp1 (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE x1) H) ⇒
    (∀st' e1 v1.
       LIST_TYPE CHAR e1 v1 ⇒
       a2 st' e1 ⇒
       EvalM ro (write_list bind_names [v1] env) st' exp2
         (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE (λstate. x2 e1 state)) H) ⇒
    (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1),st')) ⇒ a2 st' e1)) ⇒
    EvalM ro env st
      (Handle exp1 [(Pcon (SOME $var$(%%monadic_enc64%%state_exn_64%%Fail%%)) (MAP (λx. Pvar x) bind_names),exp2)])
      (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE (handle_Fail x1 x2)) H -/
theorem EvalM_handle_Fail {α δ : Type} [Nonempty α] [Nonempty δ] («%%monadic_enc64%%state_exn_64%%Fail%%» : «namespace».id mlstring mlstring) (env : sem_env v) (a1 : Prop) (ro : Prop) (st : enc_state_64) (exp1 : ast.exp) (x1 : enc_state_64 → exc α state_exn_64 × enc_state_64) (a2 : enc_state_64 → List char → Prop) (exp2 : ast.exp) (x2 : List char → enc_state_64 → exc α state_exn_64 × enc_state_64) (bind_names : List mlstring) (a : α → v → Prop) (H : (enc_state_64 → (heap_part → Prop) → Prop) ×
  (δ → fmap mlstring ffi) ×
    List (List mlstring × (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi)))) :
    ALL_DISTINCT bind_names →
      LENGTH bind_names = 1 →
        lookup_cons «%%monadic_enc64%%state_exn_64%%Fail%%» env = some (1, ExnStamp 14) →
          (a1 → EvalM ro env st exp1 (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE x1) H) →
            (∀ (st' : enc_state_64) (e1 : List char) (v1 : v),
                LIST_TYPE CHAR e1 v1 →
                  a2 st' e1 →
                    EvalM ro (write_list bind_names [v1] env) st' exp2
                      (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE fun state => x2 e1 state) H) →
              (∀ (st' : enc_state_64) (e1 : List char),
                  a1 ∧ (CONTAINER (x1 st = (M_failure (state_exn_64.Fail e1), st')) → a2 st' e1)) →
                EvalM ro env st
                  (Handle exp1
                    [(Pcon (some «%%monadic_enc64%%state_exn_64%%Fail%%») (MAP (fun x => Pvar x) bind_names), exp2)])
                  (MONAD a MONADIC_ENC64_STATE_EXN_64_TYPE (handle_Fail x1 x2)) H := by replayed

/- HOL4:  [.]
(Eq (ASM_ASM_TYPE --> LIST_TYPE WORD8) v3_enc_ --> Eq NUM v2_n_ --> Eq (LIST_TYPE LABLANG_SEC_TYPE) v1_xs_ -->
   ML_MONADBASE_EXC_TYPE (LIST_TYPE LABLANG_SEC_TYPE) MONADIC_ENC64_STATE_EXN_64_TYPE) enc_secs_64_aux enc_secs_64_aux_v -/
theorem enc_secs_64_aux_v_thm (v3_enc_ : asm → List (word (Fin 8))) (v2_n_ : Nat) (v1_xs_ : List sec) :
    PRECONDITION (enc_secs_64_aux_side v3_enc_ v2_n_ v1_xs_) →
      Arrow (ml_translator.Eq (Arrow ASM_ASM_TYPE (LIST_TYPE WORD)) v3_enc_)
        (Arrow (ml_translator.Eq NUM v2_n_)
          (Arrow (ml_translator.Eq (LIST_TYPE LABLANG_SEC_TYPE) v1_xs_)
            (ML_MONADBASE_EXC_TYPE (LIST_TYPE LABLANG_SEC_TYPE) MONADIC_ENC64_STATE_EXN_64_TYPE)))
        enc_secs_64_aux enc_secs_64_aux_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM) config_tag_bits data_to_word_recordtypeconfigseldeftag_bits_v -/
theorem data_to_word_recordtypeconfigseldeftag_bits_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE NUM data_to_word.recordtype.config.seldef.tag_bits
      data_to_word_recordtypeconfigseldeftag_bits_v := by replayed

/- HOL4: ((NUM --> NUM) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) tag_bits_fupd
    data_to_word_recordtypeconfigseldeftag_bits_fupd_v -/
theorem data_to_word_recordtypeconfigseldeftag_bits_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.tag_bits_fupd data_to_word_recordtypeconfigseldeftag_bits_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM) config_pad_bits data_to_word_recordtypeconfigseldefpad_bits_v -/
theorem data_to_word_recordtypeconfigseldefpad_bits_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE NUM data_to_word.recordtype.config.seldef.pad_bits
      data_to_word_recordtypeconfigseldefpad_bits_v := by replayed

/- HOL4: ((NUM --> NUM) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) pad_bits_fupd
    data_to_word_recordtypeconfigseldefpad_bits_fupd_v -/
theorem data_to_word_recordtypeconfigseldefpad_bits_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.pad_bits_fupd data_to_word_recordtypeconfigseldefpad_bits_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM) config_len_size data_to_word_recordtypeconfigseldeflen_size_v -/
theorem data_to_word_recordtypeconfigseldeflen_size_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE NUM data_to_word.recordtype.config.seldef.len_size
      data_to_word_recordtypeconfigseldeflen_size_v := by replayed

/- HOL4: ((NUM --> NUM) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) len_size_fupd
    data_to_word_recordtypeconfigseldeflen_size_fupd_v -/
theorem data_to_word_recordtypeconfigseldeflen_size_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.len_size_fupd data_to_word_recordtypeconfigseldeflen_size_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> NUM) config_len_bits data_to_word_recordtypeconfigseldeflen_bits_v -/
theorem data_to_word_recordtypeconfigseldeflen_bits_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE NUM data_to_word.recordtype.config.seldef.len_bits
      data_to_word_recordtypeconfigseldeflen_bits_v := by replayed

/- HOL4: ((NUM --> NUM) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) len_bits_fupd
    data_to_word_recordtypeconfigseldeflen_bits_fupd_v -/
theorem data_to_word_recordtypeconfigseldeflen_bits_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.len_bits_fupd data_to_word_recordtypeconfigseldeflen_bits_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL) config_has_longdiv data_to_word_recordtypeconfigseldefhas_longdiv_v -/
theorem data_to_word_recordtypeconfigseldefhas_longdiv_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE BOOL data_to_word.recordtype.config.seldef.has_longdiv
      data_to_word_recordtypeconfigseldefhas_longdiv_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) has_longdiv_fupd
    data_to_word_recordtypeconfigseldefhas_longdiv_fupd_v -/
theorem data_to_word_recordtypeconfigseldefhas_longdiv_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.has_longdiv_fupd data_to_word_recordtypeconfigseldefhas_longdiv_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL) config_has_imul data_to_word_recordtypeconfigseldefhas_imul_v -/
theorem data_to_word_recordtypeconfigseldefhas_imul_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE BOOL data_to_word.recordtype.config.seldef.has_imul
      data_to_word_recordtypeconfigseldefhas_imul_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) has_imul_fupd
    data_to_word_recordtypeconfigseldefhas_imul_fupd_v -/
theorem data_to_word_recordtypeconfigseldefhas_imul_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.has_imul_fupd data_to_word_recordtypeconfigseldefhas_imul_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL) config_has_idiv data_to_word_recordtypeconfigseldefhas_idiv_v -/
theorem data_to_word_recordtypeconfigseldefhas_idiv_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE BOOL data_to_word.recordtype.config.seldef.has_idiv
      data_to_word_recordtypeconfigseldefhas_idiv_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) has_idiv_fupd
    data_to_word_recordtypeconfigseldefhas_idiv_fupd_v -/
theorem data_to_word_recordtypeconfigseldefhas_idiv_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.has_idiv_fupd data_to_word_recordtypeconfigseldefhas_idiv_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL) config_has_fp_tern data_to_word_recordtypeconfigseldefhas_fp_tern_v -/
theorem data_to_word_recordtypeconfigseldefhas_fp_tern_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE BOOL data_to_word.recordtype.config.seldef.has_fp_tern
      data_to_word_recordtypeconfigseldefhas_fp_tern_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) has_fp_tern_fupd
    data_to_word_recordtypeconfigseldefhas_fp_tern_fupd_v -/
theorem data_to_word_recordtypeconfigseldefhas_fp_tern_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.has_fp_tern_fupd data_to_word_recordtypeconfigseldefhas_fp_tern_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL) config_has_fp_ops data_to_word_recordtypeconfigseldefhas_fp_ops_v -/
theorem data_to_word_recordtypeconfigseldefhas_fp_ops_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE BOOL data_to_word.recordtype.config.seldef.has_fp_ops
      data_to_word_recordtypeconfigseldefhas_fp_ops_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) has_fp_ops_fupd
    data_to_word_recordtypeconfigseldefhas_fp_ops_fupd_v -/
theorem data_to_word_recordtypeconfigseldefhas_fp_ops_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.has_fp_ops_fupd data_to_word_recordtypeconfigseldefhas_fp_ops_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL) config_has_div data_to_word_recordtypeconfigseldefhas_div_v -/
theorem data_to_word_recordtypeconfigseldefhas_div_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE BOOL data_to_word.recordtype.config.seldef.has_div
      data_to_word_recordtypeconfigseldefhas_div_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) has_div_fupd
    data_to_word_recordtypeconfigseldefhas_div_fupd_v -/
theorem data_to_word_recordtypeconfigseldefhas_div_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.has_div_fupd data_to_word_recordtypeconfigseldefhas_div_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_GC_KIND_TYPE) config_gc_kind data_to_word_recordtypeconfigseldefgc_kind_v -/
theorem data_to_word_recordtypeconfigseldefgc_kind_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_GC_KIND_TYPE data_to_word.recordtype.config.seldef.gc_kind
      data_to_word_recordtypeconfigseldefgc_kind_v := by replayed

/- HOL4: ((DATA_TO_WORD_GC_KIND_TYPE --> DATA_TO_WORD_GC_KIND_TYPE) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE)
    gc_kind_fupd data_to_word_recordtypeconfigseldefgc_kind_fupd_v -/
theorem data_to_word_recordtypeconfigseldefgc_kind_fupd_v_thm :
    Arrow (Arrow DATA_TO_WORD_GC_KIND_TYPE DATA_TO_WORD_GC_KIND_TYPE)
      (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE) data_to_word.recordtype.config.seldef.gc_kind_fupd
      data_to_word_recordtypeconfigseldefgc_kind_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL) config_call_empty_ffi data_to_word_recordtypeconfigseldefcall_empty_ffi_v -/
theorem data_to_word_recordtypeconfigseldefcall_empty_ffi_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE BOOL data_to_word.recordtype.config.seldef.call_empty_ffi
      data_to_word_recordtypeconfigseldefcall_empty_ffi_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) call_empty_ffi_fupd
    data_to_word_recordtypeconfigseldefcall_empty_ffi_fupd_v -/
theorem data_to_word_recordtypeconfigseldefcall_empty_ffi_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.call_empty_ffi_fupd data_to_word_recordtypeconfigseldefcall_empty_ffi_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> BOOL) config_be data_to_word_recordtypeconfigseldefbe_v -/
theorem data_to_word_recordtypeconfigseldefbe_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE BOOL data_to_word.recordtype.config.seldef.be data_to_word_recordtypeconfigseldefbe_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) be_fupd
    data_to_word_recordtypeconfigseldefbe_fupd_v -/
theorem data_to_word_recordtypeconfigseldefbe_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.be_fupd data_to_word_recordtypeconfigseldefbe_fupd_v := by replayed

/- HOL4: (DATA_TO_WORD_CONFIG_TYPE --> ASM_ARCH_WIDTH_TYPE) config_arch_width data_to_word_recordtypeconfigseldefarch_width_v -/
theorem data_to_word_recordtypeconfigseldefarch_width_v_thm :
    Arrow DATA_TO_WORD_CONFIG_TYPE ASM_ARCH_WIDTH_TYPE data_to_word.recordtype.config.seldef.arch_width
      data_to_word_recordtypeconfigseldefarch_width_v := by replayed

/- HOL4: ((ASM_ARCH_WIDTH_TYPE --> ASM_ARCH_WIDTH_TYPE) --> DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE)
    arch_width_fupd data_to_word_recordtypeconfigseldefarch_width_fupd_v -/
theorem data_to_word_recordtypeconfigseldefarch_width_fupd_v_thm :
    Arrow (Arrow ASM_ARCH_WIDTH_TYPE ASM_ARCH_WIDTH_TYPE) (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE)
      data_to_word.recordtype.config.seldef.arch_width_fupd data_to_word_recordtypeconfigseldefarch_width_fupd_v := by replayed

/- HOL4: (CLOS_TO_BVL_CONFIG_TYPE --> NUM) config_start clos_to_bvl_recordtypeconfigseldefstart_v -/
theorem clos_to_bvl_recordtypeconfigseldefstart_v_thm :
    Arrow CLOS_TO_BVL_CONFIG_TYPE NUM clos_to_bvl.config.start clos_to_bvl_recordtypeconfigseldefstart_v := by replayed

/- HOL4: ((NUM --> NUM) --> CLOS_TO_BVL_CONFIG_TYPE --> CLOS_TO_BVL_CONFIG_TYPE) start_fupd
    clos_to_bvl_recordtypeconfigseldefstart_fupd_v -/
theorem clos_to_bvl_recordtypeconfigseldefstart_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow CLOS_TO_BVL_CONFIG_TYPE CLOS_TO_BVL_CONFIG_TYPE)
      (fun x x_1 => { x_1 with start := x (clos_to_bvl.config.start x_1) }) clos_to_bvl_recordtypeconfigseldefstart_fupd_v := by replayed

/- HOL4: (CLOS_TO_BVL_CONFIG_TYPE --> NUM) config_next_loc clos_to_bvl_recordtypeconfigseldefnext_loc_v -/
theorem clos_to_bvl_recordtypeconfigseldefnext_loc_v_thm :
    Arrow CLOS_TO_BVL_CONFIG_TYPE NUM clos_to_bvl.config.next_loc clos_to_bvl_recordtypeconfigseldefnext_loc_v := by replayed

/- HOL4: ((NUM --> NUM) --> CLOS_TO_BVL_CONFIG_TYPE --> CLOS_TO_BVL_CONFIG_TYPE) next_loc_fupd
    clos_to_bvl_recordtypeconfigseldefnext_loc_fupd_v -/
theorem clos_to_bvl_recordtypeconfigseldefnext_loc_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow CLOS_TO_BVL_CONFIG_TYPE CLOS_TO_BVL_CONFIG_TYPE)
      (fun x x_1 => { x_1 with next_loc := x (clos_to_bvl.config.next_loc x_1) })
      clos_to_bvl_recordtypeconfigseldefnext_loc_fupd_v := by replayed

/- HOL4: (CLOS_TO_BVL_CONFIG_TYPE --> NUM) config_max_app clos_to_bvl_recordtypeconfigseldefmax_app_v -/
theorem clos_to_bvl_recordtypeconfigseldefmax_app_v_thm :
    Arrow CLOS_TO_BVL_CONFIG_TYPE NUM clos_to_bvl.config.max_app clos_to_bvl_recordtypeconfigseldefmax_app_v := by replayed

/- HOL4: ((NUM --> NUM) --> CLOS_TO_BVL_CONFIG_TYPE --> CLOS_TO_BVL_CONFIG_TYPE) max_app_fupd
    clos_to_bvl_recordtypeconfigseldefmax_app_fupd_v -/
theorem clos_to_bvl_recordtypeconfigseldefmax_app_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow CLOS_TO_BVL_CONFIG_TYPE CLOS_TO_BVL_CONFIG_TYPE)
      (fun x x_1 => { x_1 with max_app := x (clos_to_bvl.config.max_app x_1) })
      clos_to_bvl_recordtypeconfigseldefmax_app_fupd_v := by replayed

/- HOL4: (CLOS_TO_BVL_CONFIG_TYPE --> OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE) config_known_conf
    clos_to_bvl_recordtypeconfigseldefknown_conf_v -/
theorem clos_to_bvl_recordtypeconfigseldefknown_conf_v_thm :
    Arrow CLOS_TO_BVL_CONFIG_TYPE (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE) clos_to_bvl.config.known_conf
      clos_to_bvl_recordtypeconfigseldefknown_conf_v := by replayed

/- HOL4: ((OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE --> OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE) --> CLOS_TO_BVL_CONFIG_TYPE -->
   CLOS_TO_BVL_CONFIG_TYPE) known_conf_fupd clos_to_bvl_recordtypeconfigseldefknown_conf_fupd_v -/
theorem clos_to_bvl_recordtypeconfigseldefknown_conf_fupd_v_thm :
    Arrow (Arrow (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE) (OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE))
      (Arrow CLOS_TO_BVL_CONFIG_TYPE CLOS_TO_BVL_CONFIG_TYPE)
      (fun x x_1 => { x_1 with known_conf := x (clos_to_bvl.config.known_conf x_1) })
      clos_to_bvl_recordtypeconfigseldefknown_conf_fupd_v := by replayed

/- HOL4: (CLOS_TO_BVL_CONFIG_TYPE --> BOOL) config_do_mti clos_to_bvl_recordtypeconfigseldefdo_mti_v -/
theorem clos_to_bvl_recordtypeconfigseldefdo_mti_v_thm :
    Arrow CLOS_TO_BVL_CONFIG_TYPE BOOL clos_to_bvl.config.do_mti clos_to_bvl_recordtypeconfigseldefdo_mti_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> CLOS_TO_BVL_CONFIG_TYPE --> CLOS_TO_BVL_CONFIG_TYPE) do_mti_fupd
    clos_to_bvl_recordtypeconfigseldefdo_mti_fupd_v -/
theorem clos_to_bvl_recordtypeconfigseldefdo_mti_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow CLOS_TO_BVL_CONFIG_TYPE CLOS_TO_BVL_CONFIG_TYPE)
      (fun x x_1 => { x_1 with do_mti := x (clos_to_bvl.config.do_mti x_1) })
      clos_to_bvl_recordtypeconfigseldefdo_mti_fupd_v := by replayed

/- HOL4: (CLOS_TO_BVL_CONFIG_TYPE --> BOOL) config_do_call clos_to_bvl_recordtypeconfigseldefdo_call_v -/
theorem clos_to_bvl_recordtypeconfigseldefdo_call_v_thm :
    Arrow CLOS_TO_BVL_CONFIG_TYPE BOOL clos_to_bvl.config.do_call clos_to_bvl_recordtypeconfigseldefdo_call_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> CLOS_TO_BVL_CONFIG_TYPE --> CLOS_TO_BVL_CONFIG_TYPE) do_call_fupd
    clos_to_bvl_recordtypeconfigseldefdo_call_fupd_v -/
theorem clos_to_bvl_recordtypeconfigseldefdo_call_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow CLOS_TO_BVL_CONFIG_TYPE CLOS_TO_BVL_CONFIG_TYPE)
      (fun x x_1 => { x_1 with do_call := x (clos_to_bvl.config.do_call x_1) })
      clos_to_bvl_recordtypeconfigseldefdo_call_fupd_v := by replayed

/- HOL4: (CLOS_TO_BVL_CONFIG_TYPE -->
   PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE))))
    config_call_state clos_to_bvl_recordtypeconfigseldefcall_state_v -/
theorem clos_to_bvl_recordtypeconfigseldefcall_state_v_thm :
    Arrow CLOS_TO_BVL_CONFIG_TYPE
      (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE))))
      clos_to_bvl.config.call_state clos_to_bvl_recordtypeconfigseldefcall_state_v := by replayed

/- HOL4: ((PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE))) -->
    PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE)))) -->
   CLOS_TO_BVL_CONFIG_TYPE --> CLOS_TO_BVL_CONFIG_TYPE) call_state_fupd
    clos_to_bvl_recordtypeconfigseldefcall_state_fupd_v -/
theorem clos_to_bvl_recordtypeconfigseldefcall_state_fupd_v_thm :
    Arrow
      (Arrow (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE))))
        (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE)))))
      (Arrow CLOS_TO_BVL_CONFIG_TYPE CLOS_TO_BVL_CONFIG_TYPE)
      (fun x x_1 => { x_1 with call_state := x (clos_to_bvl.config.call_state x_1) })
      clos_to_bvl_recordtypeconfigseldefcall_state_fupd_v := by replayed

/- HOL4: (CLOS_KNOWN_CONFIG_TYPE --> SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE) config_val_approx_spt
    clos_known_recordtypeconfigseldefval_approx_spt_v -/
theorem clos_known_recordtypeconfigseldefval_approx_spt_v_thm :
    Arrow CLOS_KNOWN_CONFIG_TYPE (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE) clos_known.config.val_approx_spt
      clos_known_recordtypeconfigseldefval_approx_spt_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE --> SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE) -->
   CLOS_KNOWN_CONFIG_TYPE --> CLOS_KNOWN_CONFIG_TYPE) val_approx_spt_fupd
    clos_known_recordtypeconfigseldefval_approx_spt_fupd_v -/
theorem clos_known_recordtypeconfigseldefval_approx_spt_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE) (SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE))
      (Arrow CLOS_KNOWN_CONFIG_TYPE CLOS_KNOWN_CONFIG_TYPE)
      (fun x x_1 => { x_1 with val_approx_spt := x (clos_known.config.val_approx_spt x_1) })
      clos_known_recordtypeconfigseldefval_approx_spt_fupd_v := by replayed

/- HOL4: (CLOS_KNOWN_CONFIG_TYPE --> NUM) config_inline_max_body_size clos_known_recordtypeconfigseldefinline_max_body_size_v -/
theorem clos_known_recordtypeconfigseldefinline_max_body_size_v_thm :
    Arrow CLOS_KNOWN_CONFIG_TYPE NUM clos_known.config.inline_max_body_size
      clos_known_recordtypeconfigseldefinline_max_body_size_v := by replayed

/- HOL4: ((NUM --> NUM) --> CLOS_KNOWN_CONFIG_TYPE --> CLOS_KNOWN_CONFIG_TYPE) inline_max_body_size_fupd
    clos_known_recordtypeconfigseldefinline_max_body_size_fupd_v -/
theorem clos_known_recordtypeconfigseldefinline_max_body_size_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow CLOS_KNOWN_CONFIG_TYPE CLOS_KNOWN_CONFIG_TYPE)
      (fun x x_1 => { x_1 with inline_max_body_size := x (clos_known.config.inline_max_body_size x_1) })
      clos_known_recordtypeconfigseldefinline_max_body_size_fupd_v := by replayed

/- HOL4: (CLOS_KNOWN_CONFIG_TYPE --> NUM) config_inline_factor clos_known_recordtypeconfigseldefinline_factor_v -/
theorem clos_known_recordtypeconfigseldefinline_factor_v_thm :
    Arrow CLOS_KNOWN_CONFIG_TYPE NUM clos_known.config.inline_factor clos_known_recordtypeconfigseldefinline_factor_v := by replayed

/- HOL4: ((NUM --> NUM) --> CLOS_KNOWN_CONFIG_TYPE --> CLOS_KNOWN_CONFIG_TYPE) inline_factor_fupd
    clos_known_recordtypeconfigseldefinline_factor_fupd_v -/
theorem clos_known_recordtypeconfigseldefinline_factor_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow CLOS_KNOWN_CONFIG_TYPE CLOS_KNOWN_CONFIG_TYPE)
      (fun x x_1 => { x_1 with inline_factor := x (clos_known.config.inline_factor x_1) })
      clos_known_recordtypeconfigseldefinline_factor_fupd_v := by replayed

/- HOL4: (CLOS_KNOWN_CONFIG_TYPE --> NUM) config_initial_inline_factor clos_known_recordtypeconfigseldefinitial_inline_factor_v -/
theorem clos_known_recordtypeconfigseldefinitial_inline_factor_v_thm :
    Arrow CLOS_KNOWN_CONFIG_TYPE NUM clos_known.config.initial_inline_factor
      clos_known_recordtypeconfigseldefinitial_inline_factor_v := by replayed

/- HOL4: ((NUM --> NUM) --> CLOS_KNOWN_CONFIG_TYPE --> CLOS_KNOWN_CONFIG_TYPE) initial_inline_factor_fupd
    clos_known_recordtypeconfigseldefinitial_inline_factor_fupd_v -/
theorem clos_known_recordtypeconfigseldefinitial_inline_factor_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow CLOS_KNOWN_CONFIG_TYPE CLOS_KNOWN_CONFIG_TYPE)
      (fun x x_1 => { x_1 with initial_inline_factor := x (clos_known.config.initial_inline_factor x_1) })
      clos_known_recordtypeconfigseldefinitial_inline_factor_fupd_v := by replayed

/- HOL4: (BVL_TO_BVI_CONFIG_TYPE --> BOOL) config_split_main_at_seq bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_v -/
theorem bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_v_thm :
    Arrow BVL_TO_BVI_CONFIG_TYPE BOOL bvl_to_bvi.recordtype.config.seldef.split_main_at_seq
      bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> BVL_TO_BVI_CONFIG_TYPE --> BVL_TO_BVI_CONFIG_TYPE) split_main_at_seq_fupd
    bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_fupd_v -/
theorem bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow BVL_TO_BVI_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE)
      bvl_to_bvi.recordtype.config.seldef.split_main_at_seq_fupd bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_fupd_v := by replayed

/- HOL4: (BVL_TO_BVI_CONFIG_TYPE --> NUM) config_next_name3 bvl_to_bvi_recordtypeconfigseldefnext_name3_v -/
theorem bvl_to_bvi_recordtypeconfigseldefnext_name3_v_thm :
    Arrow BVL_TO_BVI_CONFIG_TYPE NUM bvl_to_bvi.recordtype.config.seldef.next_name3
      bvl_to_bvi_recordtypeconfigseldefnext_name3_v := by replayed

/- HOL4: ((NUM --> NUM) --> BVL_TO_BVI_CONFIG_TYPE --> BVL_TO_BVI_CONFIG_TYPE) next_name3_fupd
    bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd_v -/
theorem bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow BVL_TO_BVI_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE)
      bvl_to_bvi.recordtype.config.seldef.next_name3_fupd bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd_v := by replayed

/- HOL4: (BVL_TO_BVI_CONFIG_TYPE --> NUM) config_next_name2 bvl_to_bvi_recordtypeconfigseldefnext_name2_v -/
theorem bvl_to_bvi_recordtypeconfigseldefnext_name2_v_thm :
    Arrow BVL_TO_BVI_CONFIG_TYPE NUM bvl_to_bvi.recordtype.config.seldef.next_name2
      bvl_to_bvi_recordtypeconfigseldefnext_name2_v := by replayed

/- HOL4: ((NUM --> NUM) --> BVL_TO_BVI_CONFIG_TYPE --> BVL_TO_BVI_CONFIG_TYPE) next_name2_fupd
    bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd_v -/
theorem bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow BVL_TO_BVI_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE)
      bvl_to_bvi.recordtype.config.seldef.next_name2_fupd bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd_v := by replayed

/- HOL4: (BVL_TO_BVI_CONFIG_TYPE --> NUM) config_next_name1 bvl_to_bvi_recordtypeconfigseldefnext_name1_v -/
theorem bvl_to_bvi_recordtypeconfigseldefnext_name1_v_thm :
    Arrow BVL_TO_BVI_CONFIG_TYPE NUM bvl_to_bvi.recordtype.config.seldef.next_name1
      bvl_to_bvi_recordtypeconfigseldefnext_name1_v := by replayed

/- HOL4: ((NUM --> NUM) --> BVL_TO_BVI_CONFIG_TYPE --> BVL_TO_BVI_CONFIG_TYPE) next_name1_fupd
    bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd_v -/
theorem bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow BVL_TO_BVI_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE)
      bvl_to_bvi.recordtype.config.seldef.next_name1_fupd bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd_v := by replayed

/- HOL4: (BVL_TO_BVI_CONFIG_TYPE --> SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE)) config_inlines
    bvl_to_bvi_recordtypeconfigseldefinlines_v -/
theorem bvl_to_bvi_recordtypeconfigseldefinlines_v_thm :
    Arrow BVL_TO_BVI_CONFIG_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE))
      bvl_to_bvi.recordtype.config.seldef.inlines bvl_to_bvi_recordtypeconfigseldefinlines_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE) --> SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE)) -->
   BVL_TO_BVI_CONFIG_TYPE --> BVL_TO_BVI_CONFIG_TYPE) inlines_fupd bvl_to_bvi_recordtypeconfigseldefinlines_fupd_v -/
theorem bvl_to_bvi_recordtypeconfigseldefinlines_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE)) (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE)))
      (Arrow BVL_TO_BVI_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE) bvl_to_bvi.recordtype.config.seldef.inlines_fupd
      bvl_to_bvi_recordtypeconfigseldefinlines_fupd_v := by replayed

/- HOL4: (BVL_TO_BVI_CONFIG_TYPE --> NUM) config_inline_size_limit bvl_to_bvi_recordtypeconfigseldefinline_size_limit_v -/
theorem bvl_to_bvi_recordtypeconfigseldefinline_size_limit_v_thm :
    Arrow BVL_TO_BVI_CONFIG_TYPE NUM bvl_to_bvi.recordtype.config.seldef.inline_size_limit
      bvl_to_bvi_recordtypeconfigseldefinline_size_limit_v := by replayed

/- HOL4: ((NUM --> NUM) --> BVL_TO_BVI_CONFIG_TYPE --> BVL_TO_BVI_CONFIG_TYPE) inline_size_limit_fupd
    bvl_to_bvi_recordtypeconfigseldefinline_size_limit_fupd_v -/
theorem bvl_to_bvi_recordtypeconfigseldefinline_size_limit_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow BVL_TO_BVI_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE)
      bvl_to_bvi.recordtype.config.seldef.inline_size_limit_fupd bvl_to_bvi_recordtypeconfigseldefinline_size_limit_fupd_v := by replayed

/- HOL4: (BVL_TO_BVI_CONFIG_TYPE --> NUM) config_exp_cut bvl_to_bvi_recordtypeconfigseldefexp_cut_v -/
theorem bvl_to_bvi_recordtypeconfigseldefexp_cut_v_thm :
    Arrow BVL_TO_BVI_CONFIG_TYPE NUM bvl_to_bvi.recordtype.config.seldef.exp_cut
      bvl_to_bvi_recordtypeconfigseldefexp_cut_v := by replayed

/- HOL4: ((NUM --> NUM) --> BVL_TO_BVI_CONFIG_TYPE --> BVL_TO_BVI_CONFIG_TYPE) exp_cut_fupd
    bvl_to_bvi_recordtypeconfigseldefexp_cut_fupd_v -/
theorem bvl_to_bvi_recordtypeconfigseldefexp_cut_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow BVL_TO_BVI_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE)
      bvl_to_bvi.recordtype.config.seldef.exp_cut_fupd bvl_to_bvi_recordtypeconfigseldefexp_cut_fupd_v := by replayed

/- HOL4: (BVL_TO_BVI_CONFIG_TYPE --> BOOL) config_do_tmc bvl_to_bvi_recordtypeconfigseldefdo_tmc_v -/
theorem bvl_to_bvi_recordtypeconfigseldefdo_tmc_v_thm :
    Arrow BVL_TO_BVI_CONFIG_TYPE BOOL bvl_to_bvi.recordtype.config.seldef.do_tmc bvl_to_bvi_recordtypeconfigseldefdo_tmc_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> BVL_TO_BVI_CONFIG_TYPE --> BVL_TO_BVI_CONFIG_TYPE) do_tmc_fupd
    bvl_to_bvi_recordtypeconfigseldefdo_tmc_fupd_v -/
theorem bvl_to_bvi_recordtypeconfigseldefdo_tmc_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow BVL_TO_BVI_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE)
      bvl_to_bvi.recordtype.config.seldef.do_tmc_fupd bvl_to_bvi_recordtypeconfigseldefdo_tmc_fupd_v := by replayed

/- HOL4: (BVL_TO_BVI_CONFIG_TYPE --> BOOL) config_do_tailrec bvl_to_bvi_recordtypeconfigseldefdo_tailrec_v -/
theorem bvl_to_bvi_recordtypeconfigseldefdo_tailrec_v_thm :
    Arrow BVL_TO_BVI_CONFIG_TYPE BOOL bvl_to_bvi.recordtype.config.seldef.do_tailrec
      bvl_to_bvi_recordtypeconfigseldefdo_tailrec_v := by replayed

/- HOL4: ((BOOL --> BOOL) --> BVL_TO_BVI_CONFIG_TYPE --> BVL_TO_BVI_CONFIG_TYPE) do_tailrec_fupd
    bvl_to_bvi_recordtypeconfigseldefdo_tailrec_fupd_v -/
theorem bvl_to_bvi_recordtypeconfigseldefdo_tailrec_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow BVL_TO_BVI_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE)
      bvl_to_bvi.recordtype.config.seldef.do_tailrec_fupd bvl_to_bvi_recordtypeconfigseldefdo_tailrec_fupd_v := by replayed

/- HOL4: (BVL_TO_BVI_CONFIG_TYPE --> SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE)) config_bvi_inlines
    bvl_to_bvi_recordtypeconfigseldefbvi_inlines_v -/
theorem bvl_to_bvi_recordtypeconfigseldefbvi_inlines_v_thm :
    Arrow BVL_TO_BVI_CONFIG_TYPE (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE))
      bvl_to_bvi.recordtype.config.seldef.bvi_inlines bvl_to_bvi_recordtypeconfigseldefbvi_inlines_v := by replayed

/- HOL4: ((SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE) --> SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE)) -->
   BVL_TO_BVI_CONFIG_TYPE --> BVL_TO_BVI_CONFIG_TYPE) bvi_inlines_fupd
    bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd_v -/
theorem bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd_v_thm :
    Arrow (Arrow (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE)) (SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE)))
      (Arrow BVL_TO_BVI_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE) bvl_to_bvi.recordtype.config.seldef.bvi_inlines_fupd
      bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd_v := by replayed

/- HOL4: (BACKEND_CONFIG_TYPE --> WORD_TO_WORD_CONFIG_TYPE) config_word_to_word_conf
    backend_recordtypeconfigseldefword_to_word_conf_v -/
theorem backend_recordtypeconfigseldefword_to_word_conf_v_thm :
    Arrow BACKEND_CONFIG_TYPE WORD_TO_WORD_CONFIG_TYPE backend.config.word_to_word_conf
      backend_recordtypeconfigseldefword_to_word_conf_v := by replayed

/- HOL4: ((WORD_TO_WORD_CONFIG_TYPE --> WORD_TO_WORD_CONFIG_TYPE) --> BACKEND_CONFIG_TYPE --> BACKEND_CONFIG_TYPE)
    word_to_word_conf_fupd backend_recordtypeconfigseldefword_to_word_conf_fupd_v -/
theorem backend_recordtypeconfigseldefword_to_word_conf_fupd_v_thm :
    Arrow (Arrow WORD_TO_WORD_CONFIG_TYPE WORD_TO_WORD_CONFIG_TYPE) (Arrow BACKEND_CONFIG_TYPE BACKEND_CONFIG_TYPE)
      (fun x x_1 => { x_1 with word_to_word_conf := x (backend.config.word_to_word_conf x_1) })
      backend_recordtypeconfigseldefword_to_word_conf_fupd_v := by replayed

/- HOL4: (BACKEND_CONFIG_TYPE --> WORD_TO_STACK_CONFIG_TYPE) config_word_conf backend_recordtypeconfigseldefword_conf_v -/
theorem backend_recordtypeconfigseldefword_conf_v_thm :
    Arrow BACKEND_CONFIG_TYPE WORD_TO_STACK_CONFIG_TYPE backend.config.word_conf backend_recordtypeconfigseldefword_conf_v := by replayed

/- HOL4: ((WORD_TO_STACK_CONFIG_TYPE --> WORD_TO_STACK_CONFIG_TYPE) --> BACKEND_CONFIG_TYPE --> BACKEND_CONFIG_TYPE)
    word_conf_fupd backend_recordtypeconfigseldefword_conf_fupd_v -/
theorem backend_recordtypeconfigseldefword_conf_fupd_v_thm :
    Arrow (Arrow WORD_TO_STACK_CONFIG_TYPE WORD_TO_STACK_CONFIG_TYPE) (Arrow BACKEND_CONFIG_TYPE BACKEND_CONFIG_TYPE)
      (fun x x_1 => { x_1 with word_conf := x (backend.config.word_conf x_1) })
      backend_recordtypeconfigseldefword_conf_fupd_v := by replayed

/- HOL4: (BACKEND_CONFIG_TYPE --> PRESLANG_TAP_CONFIG_TYPE) config_tap_conf backend_recordtypeconfigseldeftap_conf_v -/
theorem backend_recordtypeconfigseldeftap_conf_v_thm :
    Arrow BACKEND_CONFIG_TYPE PRESLANG_TAP_CONFIG_TYPE backend.config.tap_conf backend_recordtypeconfigseldeftap_conf_v := by replayed

/- HOL4: ((PRESLANG_TAP_CONFIG_TYPE --> PRESLANG_TAP_CONFIG_TYPE) --> BACKEND_CONFIG_TYPE --> BACKEND_CONFIG_TYPE)
    tap_conf_fupd backend_recordtypeconfigseldeftap_conf_fupd_v -/
theorem backend_recordtypeconfigseldeftap_conf_fupd_v_thm :
    Arrow (Arrow PRESLANG_TAP_CONFIG_TYPE PRESLANG_TAP_CONFIG_TYPE) (Arrow BACKEND_CONFIG_TYPE BACKEND_CONFIG_TYPE)
      (fun x x_1 => { x_1 with tap_conf := x (backend.config.tap_conf x_1) })
      backend_recordtypeconfigseldeftap_conf_fupd_v := by replayed

/- HOL4: (BACKEND_CONFIG_TYPE --> LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM))) config_symbols
    backend_recordtypeconfigseldefsymbols_v -/
theorem backend_recordtypeconfigseldefsymbols_v_thm :
    Arrow BACKEND_CONFIG_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM))) backend.config.symbols
      backend_recordtypeconfigseldefsymbols_v := by replayed

/- HOL4: ((LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) --> LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM))) -->
   BACKEND_CONFIG_TYPE --> BACKEND_CONFIG_TYPE) symbols_fupd backend_recordtypeconfigseldefsymbols_fupd_v -/
theorem backend_recordtypeconfigseldefsymbols_fupd_v_thm :
    Arrow
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)))
        (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM))))
      (Arrow BACKEND_CONFIG_TYPE BACKEND_CONFIG_TYPE)
      (fun x x_1 => { x_1 with symbols := x (backend.config.symbols x_1) }) backend_recordtypeconfigseldefsymbols_fupd_v := by replayed

/- HOL4: (BACKEND_CONFIG_TYPE --> STACK_TO_LAB_CONFIG_TYPE) config_stack_conf backend_recordtypeconfigseldefstack_conf_v -/
theorem backend_recordtypeconfigseldefstack_conf_v_thm :
    Arrow BACKEND_CONFIG_TYPE STACK_TO_LAB_CONFIG_TYPE backend.config.stack_conf
      backend_recordtypeconfigseldefstack_conf_v := by replayed

/- HOL4: ((STACK_TO_LAB_CONFIG_TYPE --> STACK_TO_LAB_CONFIG_TYPE) --> BACKEND_CONFIG_TYPE --> BACKEND_CONFIG_TYPE)
    stack_conf_fupd backend_recordtypeconfigseldefstack_conf_fupd_v -/
theorem backend_recordtypeconfigseldefstack_conf_fupd_v_thm :
    Arrow (Arrow STACK_TO_LAB_CONFIG_TYPE STACK_TO_LAB_CONFIG_TYPE) (Arrow BACKEND_CONFIG_TYPE BACKEND_CONFIG_TYPE)
      (fun x x_1 => { x_1 with stack_conf := x (backend.config.stack_conf x_1) })
      backend_recordtypeconfigseldefstack_conf_fupd_v := by replayed

/- HOL4: (BACKEND_CONFIG_TYPE --> SOURCE_TO_FLAT_CONFIG_TYPE) config_source_conf backend_recordtypeconfigseldefsource_conf_v -/
theorem backend_recordtypeconfigseldefsource_conf_v_thm :
    Arrow BACKEND_CONFIG_TYPE SOURCE_TO_FLAT_CONFIG_TYPE backend.config.source_conf
      backend_recordtypeconfigseldefsource_conf_v := by replayed

/- HOL4: ((SOURCE_TO_FLAT_CONFIG_TYPE --> SOURCE_TO_FLAT_CONFIG_TYPE) --> BACKEND_CONFIG_TYPE --> BACKEND_CONFIG_TYPE)
    source_conf_fupd backend_recordtypeconfigseldefsource_conf_fupd_v -/
theorem backend_recordtypeconfigseldefsource_conf_fupd_v_thm :
    Arrow (Arrow SOURCE_TO_FLAT_CONFIG_TYPE SOURCE_TO_FLAT_CONFIG_TYPE) (Arrow BACKEND_CONFIG_TYPE BACKEND_CONFIG_TYPE)
      (fun x x_1 => { x_1 with source_conf := x (backend.config.source_conf x_1) })
      backend_recordtypeconfigseldefsource_conf_fupd_v := by replayed

/- HOL4: (BACKEND_CONFIG_TYPE --> LAB_TO_TARGET_CONFIG_TYPE) config_lab_conf backend_recordtypeconfigseldeflab_conf_v -/
theorem backend_recordtypeconfigseldeflab_conf_v_thm :
    Arrow BACKEND_CONFIG_TYPE LAB_TO_TARGET_CONFIG_TYPE backend.config.lab_conf backend_recordtypeconfigseldeflab_conf_v := by replayed

/- HOL4: ((LAB_TO_TARGET_CONFIG_TYPE --> LAB_TO_TARGET_CONFIG_TYPE) --> BACKEND_CONFIG_TYPE --> BACKEND_CONFIG_TYPE)
    lab_conf_fupd backend_recordtypeconfigseldeflab_conf_fupd_v -/
theorem backend_recordtypeconfigseldeflab_conf_fupd_v_thm :
    Arrow (Arrow LAB_TO_TARGET_CONFIG_TYPE LAB_TO_TARGET_CONFIG_TYPE) (Arrow BACKEND_CONFIG_TYPE BACKEND_CONFIG_TYPE)
      (fun x x_1 => { x_1 with lab_conf := x (backend.config.lab_conf x_1) })
      backend_recordtypeconfigseldeflab_conf_fupd_v := by replayed

/- HOL4: (BACKEND_CONFIG_TYPE --> LIST_TYPE STRING_TYPE) config_exported backend_recordtypeconfigseldefexported_v -/
theorem backend_recordtypeconfigseldefexported_v_thm :
    Arrow BACKEND_CONFIG_TYPE (LIST_TYPE STRING_TYPE) backend.config.exported backend_recordtypeconfigseldefexported_v := by replayed

/- HOL4: ((LIST_TYPE STRING_TYPE --> LIST_TYPE STRING_TYPE) --> BACKEND_CONFIG_TYPE --> BACKEND_CONFIG_TYPE) exported_fupd
    backend_recordtypeconfigseldefexported_fupd_v -/
theorem backend_recordtypeconfigseldefexported_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE STRING_TYPE) (LIST_TYPE STRING_TYPE)) (Arrow BACKEND_CONFIG_TYPE BACKEND_CONFIG_TYPE)
      (fun x x_1 => { x_1 with exported := x (backend.config.exported x_1) })
      backend_recordtypeconfigseldefexported_fupd_v := by replayed

/- HOL4: (BACKEND_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) config_data_conf backend_recordtypeconfigseldefdata_conf_v -/
theorem backend_recordtypeconfigseldefdata_conf_v_thm :
    Arrow BACKEND_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE backend.config.data_conf backend_recordtypeconfigseldefdata_conf_v := by replayed

/- HOL4: ((DATA_TO_WORD_CONFIG_TYPE --> DATA_TO_WORD_CONFIG_TYPE) --> BACKEND_CONFIG_TYPE --> BACKEND_CONFIG_TYPE)
    data_conf_fupd backend_recordtypeconfigseldefdata_conf_fupd_v -/
theorem backend_recordtypeconfigseldefdata_conf_fupd_v_thm :
    Arrow (Arrow DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE) (Arrow BACKEND_CONFIG_TYPE BACKEND_CONFIG_TYPE)
      (fun x x_1 => { x_1 with data_conf := x (backend.config.data_conf x_1) })
      backend_recordtypeconfigseldefdata_conf_fupd_v := by replayed

/- HOL4: (BACKEND_CONFIG_TYPE --> CLOS_TO_BVL_CONFIG_TYPE) config_clos_conf backend_recordtypeconfigseldefclos_conf_v -/
theorem backend_recordtypeconfigseldefclos_conf_v_thm :
    Arrow BACKEND_CONFIG_TYPE CLOS_TO_BVL_CONFIG_TYPE backend.config.clos_conf backend_recordtypeconfigseldefclos_conf_v := by replayed

/- HOL4: ((CLOS_TO_BVL_CONFIG_TYPE --> CLOS_TO_BVL_CONFIG_TYPE) --> BACKEND_CONFIG_TYPE --> BACKEND_CONFIG_TYPE) clos_conf_fupd
    backend_recordtypeconfigseldefclos_conf_fupd_v -/
theorem backend_recordtypeconfigseldefclos_conf_fupd_v_thm :
    Arrow (Arrow CLOS_TO_BVL_CONFIG_TYPE CLOS_TO_BVL_CONFIG_TYPE) (Arrow BACKEND_CONFIG_TYPE BACKEND_CONFIG_TYPE)
      (fun x x_1 => { x_1 with clos_conf := x (backend.config.clos_conf x_1) })
      backend_recordtypeconfigseldefclos_conf_fupd_v := by replayed

/- HOL4: (BACKEND_CONFIG_TYPE --> BVL_TO_BVI_CONFIG_TYPE) config_bvl_conf backend_recordtypeconfigseldefbvl_conf_v -/
theorem backend_recordtypeconfigseldefbvl_conf_v_thm :
    Arrow BACKEND_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE backend.config.bvl_conf backend_recordtypeconfigseldefbvl_conf_v := by replayed

/- HOL4: ((BVL_TO_BVI_CONFIG_TYPE --> BVL_TO_BVI_CONFIG_TYPE) --> BACKEND_CONFIG_TYPE --> BACKEND_CONFIG_TYPE) bvl_conf_fupd
    backend_recordtypeconfigseldefbvl_conf_fupd_v -/
theorem backend_recordtypeconfigseldefbvl_conf_fupd_v_thm :
    Arrow (Arrow BVL_TO_BVI_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE) (Arrow BACKEND_CONFIG_TYPE BACKEND_CONFIG_TYPE)
      (fun x x_1 => { x_1 with bvl_conf := x (backend.config.bvl_conf x_1) })
      backend_recordtypeconfigseldefbvl_conf_fupd_v := by replayed

/- HOL4: (ASM_ASM_CONFIG_TYPE --> BACKEND_CONFIG_TYPE --> LIST_TYPE LABLANG_SEC_TYPE --> LIST_TYPE NUM -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))) from_lab
    backend_from_lab_v -/
theorem backend_from_lab_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE LABLANG_SEC_TYPE)
          (Arrow (LIST_TYPE NUM)
            (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))))))
      from_lab backend_from_lab_v := by replayed

/- HOL4: (BACKEND_CONFIG_TYPE --> LIST_TYPE NUM --> OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) LAB_TO_TARGET_CONFIG_TYPE) -->
   OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD8) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))) attach_bitmaps
    backend_attach_bitmaps_v -/
theorem backend_attach_bitmaps_v_thm :
    Arrow BACKEND_CONFIG_TYPE
      (Arrow (LIST_TYPE NUM)
        (Arrow (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) LAB_TO_TARGET_CONFIG_TYPE))
          (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))))
      attach_bitmaps backend_attach_bitmaps_v := by replayed

/- HOL4: (NUM --> ASM_ASM_CONFIG_TYPE --> BOOL) reg_ok asm_reg_ok_v -/
theorem asm_reg_ok_v_thm : Arrow NUM (Arrow ASM_ASM_CONFIG_TYPE BOOL) reg_ok asm_reg_ok_v := by replayed

/- HOL4: (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE --> ASM_REG_IMM_TYPE --> ASM_ASM_CONFIG_TYPE --> BOOL) reg_imm_ok
    asm_reg_imm_ok_v -/
theorem asm_reg_imm_ok_v_thm :
    Arrow (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE) (Arrow ASM_REG_IMM_TYPE (Arrow ASM_ASM_CONFIG_TYPE BOOL)) reg_imm_ok
      asm_reg_imm_ok_v := by replayed

/- HOL4: (NUM --> PAIR_TYPE INT INT --> INT --> BOOL) offset_ok asm_offset_ok_v -/
theorem asm_offset_ok_v_thm :
    Arrow NUM (Arrow (PAIR_TYPE INT INT) (Arrow INT BOOL)) offset_ok asm_offset_ok_v := by replayed

/- HOL4: (PAIR_TYPE INT INT --> INT --> BOOL) int_offset_ok asm_int_offset_ok_v -/
theorem asm_int_offset_ok_v_thm :
    Arrow (PAIR_TYPE INT INT) (Arrow INT BOOL) int_offset_ok asm_int_offset_ok_v := by replayed

/- HOL4: (ASM_INST_TYPE --> ASM_ASM_CONFIG_TYPE --> BOOL) inst_ok asm_inst_ok_v -/
theorem asm_inst_ok_v_thm : Arrow ASM_INST_TYPE (Arrow ASM_ASM_CONFIG_TYPE BOOL) inst_ok asm_inst_ok_v := by replayed

/- HOL4: (NUM --> ASM_ASM_CONFIG_TYPE --> BOOL) fp_reg_ok asm_fp_reg_ok_v -/
theorem asm_fp_reg_ok_v_thm : Arrow NUM (Arrow ASM_ASM_CONFIG_TYPE BOOL) fp_reg_ok asm_fp_reg_ok_v := by replayed

/- HOL4: (ASM_FP_TYPE --> ASM_ASM_CONFIG_TYPE --> BOOL) fp_ok asm_fp_ok_v -/
theorem asm_fp_ok_v_thm : Arrow ASM_FP_TYPE (Arrow ASM_ASM_CONFIG_TYPE BOOL) fp_ok asm_fp_ok_v := by replayed

/- HOL4: (ASM_CMP_TYPE --> NUM --> ASM_REG_IMM_TYPE --> ASM_ASM_CONFIG_TYPE --> BOOL) cmp_ok asm_cmp_ok_v -/
theorem asm_cmp_ok_v_thm :
    Arrow ASM_CMP_TYPE (Arrow NUM (Arrow ASM_REG_IMM_TYPE (Arrow ASM_ASM_CONFIG_TYPE BOOL))) cmp_ok asm_cmp_ok_v := by replayed

/- HOL4: (ASM_ASM_TYPE --> ASM_ASM_CONFIG_TYPE --> BOOL) asm_ok asm_asm_ok_v -/
theorem asm_asm_ok_v_thm : Arrow ASM_ASM_TYPE (Arrow ASM_ASM_CONFIG_TYPE BOOL) asm_ok asm_asm_ok_v := by replayed

/- HOL4: (ASM_ARITH_TYPE --> ASM_ASM_CONFIG_TYPE --> BOOL) arith_ok asm_arith_ok_v -/
theorem asm_arith_ok_v_thm : Arrow ASM_ARITH_TYPE (Arrow ASM_ASM_CONFIG_TYPE BOOL) arith_ok asm_arith_ok_v := by replayed

/- HOL4: (ASM_ARCHITECTURE_TYPE --> ASM_ARCH_WIDTH_TYPE) arch_wordsize asm_arch_wordsize_v -/
theorem asm_arch_wordsize_v_thm :
    Arrow ASM_ARCHITECTURE_TYPE ASM_ARCH_WIDTH_TYPE arch_wordsize asm_arch_wordsize_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM) arch_width_bits asm_arch_width_bits_v -/
theorem asm_arch_width_bits_v_thm : Arrow ASM_ARCH_WIDTH_TYPE NUM arch_width_bits asm_arch_width_bits_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM) arch_shift asm_arch_shift_v -/
theorem asm_arch_shift_v_thm : Arrow ASM_ARCH_WIDTH_TYPE NUM arch_shift asm_arch_shift_v := by replayed

/- HOL4: (ASM_ARCH_WIDTH_TYPE --> NUM) arch_bytes asm_arch_bytes_v -/
theorem asm_arch_bytes_v_thm : Arrow ASM_ARCH_WIDTH_TYPE NUM arch_bytes asm_arch_bytes_v := by replayed

end from_labProg
