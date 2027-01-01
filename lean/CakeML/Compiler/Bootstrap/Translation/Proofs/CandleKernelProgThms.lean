import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlsexp
import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.SexpProg
import CakeML.Candle.Prover.CandleKernelProg
import CakeML.Candle.Prover.CandleProg
import CakeML.Candle.Prover.Compute.Compute
import CakeML.Candle.Prover.Compute.ComputeEval
import CakeML.Candle.Prover.Compute.ComputeExec
import CakeML.Candle.Prover.Compute.ComputeSyntax
import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg
import CakeML.Candle.Standard.MlKernel.PrintThm
import CakeML.Candle.Standard.Monadic.HolKernel
import CakeML.Candle.Standard.Syntax.HolSyntax
import CakeML.Characteristic.CfFFIType
import CakeML.Characteristic.CfFFITypeExtras
import CakeML.Characteristic.CfHeapsBase
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Prelude.BagExtra
import CakeML.Prelude.BagImage
import CakeML.Prelude.BagOrder
import CakeML.Prelude.BasisOperations
import CakeML.Prelude.Byte
import CakeML.Prelude.CandleLists
import CakeML.Prelude.CandleSizes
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
import CakeML.Prelude.RegexpCompiler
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
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.CandleKernelProg
import CakeML.Replay.CandleKernelProofs5
import CakeML.Replay.LoadProofs
/-! Theorems that HOL4 generates with its translator from functions to CakeML code (ml_translatorLib). The statements come from HOL4; the proofs are HOL4's own, translated and checked by Lean's kernel (CakeML/Replay). -/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Classical
namespace candle_kernelProg
open HOL
open SexpProg (SEXP_TYPE)
open cfFFIType (ffi)
open cfHeapsBase (ffi_result heap_part)
open compute (check_cexp_closed check_consts check_eqn check_var compute compute_add compute_default_clock compute_init compute_thms const_list var_list)
open compute_eval (check dest_binary dest_cexp dest_num dest_numeral dest_numeral_opt list_dest_comb map mapOption option)
open compute_exec (binop_add binop_div binop_eq binop_less binop_mod binop_mul binop_sub build_funs ce compile_to_ce cv2term cv_F cv_T env_lookup exec exec_list get_code monop monop_fst monop_ispair monop_snd to_ce to_num)
open compute_syntax (SAFEDIV SAFEMOD app_type compute_exp num2bit uop)
open holKernel (hol_exn hol_refs thm)
open holSyntax (term type update)
open ml_hol_kernel_funsProg (HOL_EXN_TYPE HOL_STORE TERM_TYPE THM_TYPE TYPE_TYPE UPDATE_TYPE)
open ml_monadBase (exc)
open ml_monad_translator (ArrowM ArrowP MONAD PURE)
open ml_translator (Arrow BOOL EqualityType LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE VECTOR_TYPE)
open mlsexp (sexp)
open mlstring (mlstring)
open print_thm (term_to_v thm_to_string thm_to_v ty_to_v update_to_v)
open regexp_compiler (vector)
open semanticPrimitives (result v)
open std_prelude (OPTION_TYPE)

/- HOL4: (COMPUTE_SYNTAX_COMPUTE_EXP_TYPE --> LIST_TYPE STRING_TYPE) var_list var_list_v -/
theorem var_list_v_thm : Arrow COMPUTE_SYNTAX_COMPUTE_EXP_TYPE (LIST_TYPE STRING_TYPE) var_list var_list_v := by replayed

/- HOL4: (UPDATE_TYPE --> SEXP_TYPE) update_to_v update_to_v_v -/
theorem update_to_v_v_thm : Arrow UPDATE_TYPE SEXP_TYPE update_to_v update_to_v_v := by replayed

/- HOL4: (TYPE_TYPE --> SEXP_TYPE) ty_to_v ty_to_v_v -/
theorem ty_to_v_v_thm : Arrow TYPE_TYPE SEXP_TYPE ty_to_v ty_to_v_v := by replayed

/- HOL4: (COMPUTE_EXEC_CV_TYPE --> NUM) to_num to_num_v -/
theorem to_num_v_thm : Arrow COMPUTE_EXEC_CV_TYPE NUM to_num to_num_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) COMPUTE_SYNTAX_COMPUTE_EXP_TYPE)) -->
   LIST_TYPE STRING_TYPE --> COMPUTE_SYNTAX_COMPUTE_EXP_TYPE --> COMPUTE_EXEC_CE_TYPE) to_ce to_ce_v -/
theorem to_ce_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) COMPUTE_SYNTAX_COMPUTE_EXP_TYPE)))
      (Arrow (LIST_TYPE STRING_TYPE) (Arrow COMPUTE_SYNTAX_COMPUTE_EXP_TYPE COMPUTE_EXEC_CE_TYPE)) to_ce to_ce_v := by replayed

/- HOL4: (THM_TYPE --> SEXP_TYPE) thm_to_v thm_to_v_v -/
theorem thm_to_v_v_thm : Arrow THM_TYPE SEXP_TYPE thm_to_v thm_to_v_v := by replayed

/- HOL4: (LIST_TYPE UPDATE_TYPE --> THM_TYPE --> STRING_TYPE) thm_to_string thm_to_string_v -/
theorem thm_to_string_v_thm :
    Arrow (LIST_TYPE UPDATE_TYPE) (Arrow THM_TYPE STRING_TYPE) thm_to_string thm_to_string_v := by replayed

/- HOL4: (TERM_TYPE --> SEXP_TYPE) term_to_v term_to_v_v -/
theorem term_to_v_v_thm : Arrow TERM_TYPE SEXP_TYPE term_to_v term_to_v_v := by replayed

/- HOL4: (NUM --> NUM --> NUM) $SAFEMOD safemod_v -/
theorem safemod_v_thm : Arrow NUM (Arrow NUM NUM) SAFEMOD safemod_v := by replayed

/- HOL4: (NUM --> NUM --> NUM) $SAFEDIV safediv_v -/
theorem safediv_v_thm : Arrow NUM (Arrow NUM NUM) SAFEDIV safediv_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (PURE (b --> OPTION_TYPE a)) (ArrowM F (HOL_STORE,p) (PURE b) (MONAD a HOL_EXN_TYPE)) option
    option_v -/
theorem option_v_thm {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (b : β → v → Prop) (a : α → v → Prop) :
    ArrowP False (HOL_STORE, p) (PURE (Arrow b (OPTION_TYPE a)))
      (ArrowM False (HOL_STORE, p) (PURE b) (MONAD a HOL_EXN_TYPE)) option option_v := by replayed

/- HOL4: (NUM --> TERM_TYPE) num2bit num2bit_v -/
theorem num2bit_v_thm : Arrow NUM TERM_TYPE num2bit num2bit_v := by replayed

/- HOL4: (COMPUTE_SYNTAX_UOP_TYPE --> COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) monop monop_v -/
theorem monop_v_thm :
    Arrow COMPUTE_SYNTAX_UOP_TYPE (Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE) monop monop_v := by replayed

/- HOL4: (COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) monop_snd monop_snd_v -/
theorem monop_snd_v_thm : Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE monop_snd monop_snd_v := by replayed

/- HOL4: (COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) monop_ispair monop_ispair_v -/
theorem monop_ispair_v_thm : Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE monop_ispair monop_ispair_v := by replayed

/- HOL4: (COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) monop_fst monop_fst_v -/
theorem monop_fst_v_thm : Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE monop_fst monop_fst_v := by replayed

/- HOL4: ((b --> OPTION_TYPE a) --> LIST_TYPE b --> OPTION_TYPE (LIST_TYPE a)) mapOption mapoption_v -/
theorem mapoption_v_thm {α β : Type} [Nonempty α] [Nonempty β] (b : β → v → Prop) (a : α → v → Prop) :
    Arrow (Arrow b (OPTION_TYPE a)) (Arrow (LIST_TYPE b) (OPTION_TYPE (LIST_TYPE a))) mapOption mapoption_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (ArrowM F (HOL_STORE,p) (PURE d) (MONAD b HOL_EXN_TYPE))
    (ArrowM F (HOL_STORE,p) (PURE (LIST_TYPE d)) (MONAD (LIST_TYPE b) HOL_EXN_TYPE)) map map_2_v -/
theorem map_2_v_thm {β δ ffi : Type} [Nonempty β] [Nonempty δ] [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (d : δ → v → Prop) (b : β → v → Prop) :
    ArrowP False (HOL_STORE, p) (ArrowM False (HOL_STORE, p) (PURE d) (MONAD b HOL_EXN_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE d)) (MONAD (LIST_TYPE b) HOL_EXN_TYPE)) map map_2_v := by replayed

/- HOL4: (LIST_TYPE TERM_TYPE --> TERM_TYPE --> LIST_TYPE TERM_TYPE) list_dest_comb list_dest_comb_v -/
theorem list_dest_comb_v_thm :
    Arrow (LIST_TYPE TERM_TYPE) (Arrow TERM_TYPE (LIST_TYPE TERM_TYPE)) list_dest_comb list_dest_comb_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (PURE NUM) (ArrowM F (HOL_STORE,p) (PURE (VECTOR_TYPE a)) (MONAD a HOL_EXN_TYPE)) get_code
    get_code_v -/
theorem get_code_v_thm {α ffi : Type} [Nonempty α] [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (a : α → v → Prop) :
    ArrowP False (HOL_STORE, p) (PURE NUM) (ArrowM False (HOL_STORE, p) (PURE (VECTOR_TYPE a)) (MONAD a HOL_EXN_TYPE))
      get_code get_code_v := by replayed

/- HOL4:  [.] (a --> LIST_TYPE a --> NUM) findi findi_1_v -/
theorem findi_1_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a → Arrow a (Arrow (LIST_TYPE a) NUM) findi findi_1_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (PURE (VECTOR_TYPE COMPUTE_EXEC_CE_TYPE))
    (ArrowM F (HOL_STORE,p) (PURE (LIST_TYPE COMPUTE_EXEC_CV_TYPE))
       (ArrowM F (HOL_STORE,p) (PURE NUM)
          (ArrowM F (HOL_STORE,p) (PURE COMPUTE_EXEC_CE_TYPE) (MONAD COMPUTE_EXEC_CV_TYPE HOL_EXN_TYPE)))) exec exec_v -/
theorem exec_v_thm {ffi : Type} [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    ArrowP False (HOL_STORE, p) (PURE (VECTOR_TYPE COMPUTE_EXEC_CE_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE COMPUTE_EXEC_CV_TYPE))
        (ArrowM False (HOL_STORE, p) (PURE NUM)
          (ArrowM False (HOL_STORE, p) (PURE COMPUTE_EXEC_CE_TYPE) (MONAD COMPUTE_EXEC_CV_TYPE HOL_EXN_TYPE))))
      exec exec_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (PURE (VECTOR_TYPE COMPUTE_EXEC_CE_TYPE))
    (ArrowM F (HOL_STORE,p) (PURE (LIST_TYPE COMPUTE_EXEC_CV_TYPE))
       (ArrowM F (HOL_STORE,p) (PURE NUM)
          (ArrowM F (HOL_STORE,p) (PURE (LIST_TYPE COMPUTE_EXEC_CE_TYPE))
             (ArrowM F (HOL_STORE,p) (PURE (LIST_TYPE COMPUTE_EXEC_CV_TYPE))
                (MONAD (LIST_TYPE COMPUTE_EXEC_CV_TYPE) HOL_EXN_TYPE))))) exec_list exec_list_v -/
theorem exec_list_v_thm {ffi : Type} [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    ArrowP False (HOL_STORE, p) (PURE (VECTOR_TYPE COMPUTE_EXEC_CE_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE COMPUTE_EXEC_CV_TYPE))
        (ArrowM False (HOL_STORE, p) (PURE NUM)
          (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE COMPUTE_EXEC_CE_TYPE))
            (ArrowM False (HOL_STORE, p) (PURE (LIST_TYPE COMPUTE_EXEC_CV_TYPE))
              (MONAD (LIST_TYPE COMPUTE_EXEC_CV_TYPE) HOL_EXN_TYPE)))))
      exec_list exec_list_v := by replayed

/- HOL4: (NUM --> LIST_TYPE COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) env_lookup env_lookup_v -/
theorem env_lookup_v_thm :
    Arrow NUM (Arrow (LIST_TYPE COMPUTE_EXEC_CV_TYPE) COMPUTE_EXEC_CV_TYPE) env_lookup env_lookup_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD NUM HOL_EXN_TYPE) dest_numeral dest_numeral_v -/
theorem dest_numeral_v_thm {ffi : Type} [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD NUM HOL_EXN_TYPE) dest_numeral dest_numeral_v := by replayed

/- HOL4: (TERM_TYPE --> OPTION_TYPE NUM) dest_numeral_opt dest_numeral_opt_v -/
theorem dest_numeral_opt_v_thm : Arrow TERM_TYPE (OPTION_TYPE NUM) dest_numeral_opt dest_numeral_opt_v := by replayed

/- HOL4: (TERM_TYPE --> OPTION_TYPE NUM) dest_num dest_num_v -/
theorem dest_num_v_thm : Arrow TERM_TYPE (OPTION_TYPE NUM) dest_num dest_num_v := by replayed

/- HOL4: (TERM_TYPE --> OPTION_TYPE COMPUTE_SYNTAX_COMPUTE_EXP_TYPE) dest_cexp dest_cexp_v -/
theorem dest_cexp_v_thm :
    Arrow TERM_TYPE (OPTION_TYPE COMPUTE_SYNTAX_COMPUTE_EXP_TYPE) dest_cexp dest_cexp_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (PURE TERM_TYPE)
    (ArrowM F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE TERM_TYPE TERM_TYPE) HOL_EXN_TYPE)) dest_binary
    dest_binary_v -/
theorem dest_binary_v_thm {ffi : Type} [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE)
      (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD (PAIR_TYPE TERM_TYPE TERM_TYPE) HOL_EXN_TYPE)) dest_binary
      dest_binary_v := by replayed

/- HOL4: COMPUTE_EXEC_CV_TYPE cv_T cv_t_v -/
theorem cv_t_v_thm : COMPUTE_EXEC_CV_TYPE cv_T cv_t_v := by replayed

/- HOL4: COMPUTE_EXEC_CV_TYPE cv_F cv_f_v -/
theorem cv_f_v_thm : COMPUTE_EXEC_CV_TYPE cv_F cv_f_v := by replayed

/- HOL4: (COMPUTE_EXEC_CV_TYPE --> TERM_TYPE) cv2term cv2term_v -/
theorem cv2term_v_thm : Arrow COMPUTE_EXEC_CV_TYPE TERM_TYPE cv2term cv2term_v := by replayed

/- HOL4: (COMPUTE_SYNTAX_COMPUTE_EXP_TYPE --> LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) const_list const_list_v -/
theorem const_list_v_thm :
    Arrow COMPUTE_SYNTAX_COMPUTE_EXP_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) const_list const_list_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE (LIST_TYPE THM_TYPE) (LIST_TYPE THM_TYPE)))
    (ArrowM F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) compute compute_v -/
theorem compute_v_thm {ffi : Type} [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    ArrowP False (HOL_STORE, p) (PURE (PAIR_TYPE (LIST_TYPE THM_TYPE) (LIST_TYPE THM_TYPE)))
      (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) compute compute_v := by replayed

/- HOL4: LIST_TYPE THM_TYPE compute_thms compute_thms_v -/
theorem compute_thms_v_thm : LIST_TYPE THM_TYPE compute_thms compute_thms_v := by replayed

/- HOL4: (LIST_TYPE THM_TYPE --> BOOL) compute_init compute_init_v -/
theorem compute_init_v_thm : Arrow (LIST_TYPE THM_TYPE) BOOL compute_init compute_init_v := by replayed

/- HOL4: NUM compute_default_clock compute_default_clock_v -/
theorem compute_default_clock_v_thm : NUM compute_default_clock compute_default_clock_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (PURE (LIST_TYPE THM_TYPE))
    (ArrowM F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) compute_add compute_add_v -/
theorem compute_add_v_thm {ffi : Type} [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE THM_TYPE))
      (ArrowM False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) compute_add compute_add_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) COMPUTE_SYNTAX_COMPUTE_EXP_TYPE)) -->
   PAIR_TYPE a (PAIR_TYPE (LIST_TYPE STRING_TYPE) COMPUTE_SYNTAX_COMPUTE_EXP_TYPE) --> COMPUTE_EXEC_CE_TYPE)
    compile_to_ce compile_to_ce_v -/
theorem compile_to_ce_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) COMPUTE_SYNTAX_COMPUTE_EXP_TYPE)))
      (Arrow (PAIR_TYPE a (PAIR_TYPE (LIST_TYPE STRING_TYPE) COMPUTE_SYNTAX_COMPUTE_EXP_TYPE)) COMPUTE_EXEC_CE_TYPE)
      compile_to_ce compile_to_ce_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (PURE TERM_TYPE) (MONAD STRING_TYPE HOL_EXN_TYPE) check_var check_var_v -/
theorem check_var_v_thm {ffi : Type} [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    ArrowP False (HOL_STORE, p) (PURE TERM_TYPE) (MONAD STRING_TYPE HOL_EXN_TYPE) check_var check_var_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (PURE BOOL) (MONAD UNIT_TYPE HOL_EXN_TYPE) check check_v -/
theorem check_v_thm {ffi : Type} [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    ArrowP False (HOL_STORE, p) (PURE BOOL) (MONAD UNIT_TYPE HOL_EXN_TYPE) check check_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (PURE THM_TYPE)
    (MONAD (PAIR_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) COMPUTE_SYNTAX_COMPUTE_EXP_TYPE)) HOL_EXN_TYPE)
    check_eqn check_eqn_v -/
theorem check_eqn_v_thm {ffi : Type} [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    ArrowP False (HOL_STORE, p) (PURE THM_TYPE)
      (MONAD (PAIR_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) COMPUTE_SYNTAX_COMPUTE_EXP_TYPE)) HOL_EXN_TYPE)
      check_eqn check_eqn_v := by replayed

/- HOL4: ArrowP F (HOL_STORE,p) (PURE (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)))
    (ArrowM F (HOL_STORE,p) (PURE STRING_TYPE)
       (ArrowM F (HOL_STORE,p) (PURE COMPUTE_SYNTAX_COMPUTE_EXP_TYPE) (MONAD UNIT_TYPE HOL_EXN_TYPE))) check_consts
    check_consts_v -/
theorem check_consts_v_thm {ffi : Type} [Nonempty ffi] (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    ArrowP False (HOL_STORE, p) (PURE (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)))
      (ArrowM False (HOL_STORE, p) (PURE STRING_TYPE)
        (ArrowM False (HOL_STORE, p) (PURE COMPUTE_SYNTAX_COMPUTE_EXP_TYPE) (MONAD UNIT_TYPE HOL_EXN_TYPE)))
      check_consts check_consts_v := by replayed

/- HOL4: (LIST_TYPE STRING_TYPE --> COMPUTE_SYNTAX_COMPUTE_EXP_TYPE --> BOOL) check_cexp_closed check_cexp_closed_v -/
theorem check_cexp_closed_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow COMPUTE_SYNTAX_COMPUTE_EXP_TYPE BOOL) check_cexp_closed check_cexp_closed_v := by replayed

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) COMPUTE_SYNTAX_COMPUTE_EXP_TYPE)) -->
   VECTOR_TYPE COMPUTE_EXEC_CE_TYPE) build_funs build_funs_v -/
theorem build_funs_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) COMPUTE_SYNTAX_COMPUTE_EXP_TYPE)))
      (VECTOR_TYPE COMPUTE_EXEC_CE_TYPE) build_funs build_funs_v := by replayed

/- HOL4: (COMPUTE_SYNTAX_BINOP_TYPE --> COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) binop binop_v -/
theorem binop_v_thm :
    Arrow COMPUTE_SYNTAX_BINOP_TYPE (Arrow COMPUTE_EXEC_CV_TYPE (Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE))
      compute_exec.binop binop_v := by replayed

/- HOL4: (COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) binop_sub binop_sub_v -/
theorem binop_sub_v_thm :
    Arrow COMPUTE_EXEC_CV_TYPE (Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE) binop_sub binop_sub_v := by replayed

/- HOL4: (COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) binop_mul binop_mul_v -/
theorem binop_mul_v_thm :
    Arrow COMPUTE_EXEC_CV_TYPE (Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE) binop_mul binop_mul_v := by replayed

/- HOL4: (COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) binop_mod binop_mod_v -/
theorem binop_mod_v_thm :
    Arrow COMPUTE_EXEC_CV_TYPE (Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE) binop_mod binop_mod_v := by replayed

/- HOL4: (COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) binop_less binop_less_v -/
theorem binop_less_v_thm :
    Arrow COMPUTE_EXEC_CV_TYPE (Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE) binop_less binop_less_v := by replayed

/- HOL4:  [.] (a --> a --> COMPUTE_EXEC_CV_TYPE) binop_eq binop_eq_v -/
theorem binop_eq_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    EqualityType a → Arrow a (Arrow a COMPUTE_EXEC_CV_TYPE) binop_eq binop_eq_v := by replayed

/- HOL4: (COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) binop_div binop_div_v -/
theorem binop_div_v_thm :
    Arrow COMPUTE_EXEC_CV_TYPE (Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE) binop_div binop_div_v := by replayed

/- HOL4: (COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE --> COMPUTE_EXEC_CV_TYPE) binop_add binop_add_v -/
theorem binop_add_v_thm :
    Arrow COMPUTE_EXEC_CV_TYPE (Arrow COMPUTE_EXEC_CV_TYPE COMPUTE_EXEC_CV_TYPE) binop_add binop_add_v := by replayed

/- HOL4: (NUM --> TYPE_TYPE) app_type app_type_v -/
theorem app_type_v_thm : Arrow NUM TYPE_TYPE app_type app_type_v := by replayed

end candle_kernelProg
