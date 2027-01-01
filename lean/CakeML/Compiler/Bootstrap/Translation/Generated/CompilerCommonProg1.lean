import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.PresLang
import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.CompilerCommonProg
import CakeML.Compiler.Bootstrap.Translation.FromLabProg
import CakeML.Compiler.Bootstrap.Translation.InferProg
import CakeML.Compiler.Bootstrap.Translation.PrintingProg
import CakeML.Compiler.Compiler
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Inference.Infer
import CakeML.CvTranslator.CvNested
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
import CakeML.Semantics.Namespace
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.TypeSystem
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg9
import CakeML.Compiler.Bootstrap.Translation.Generated.PrintingProg
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace compiler_commonProg
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open ast (Aalloc Andalso App Arith Aw8alloc CharT Compare Con Equality FFI Fun Ident If Implode IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Pcon Pvar RoundDown StrLit Strcat Strlen Strsub Test Word8 arith div_round exp lop op opb pat prim_type test)
open compiler (compile_error current_build_info_str help_string)
open from_labProg (BACKEND_CONFIG_TYPE NAMESPACE_NAMESPACE_TYPE PRESLANG_TAP_CONFIG_TYPE)
open infer (inf_env init_config)
open inferProg (INFER_INF_ENV_TYPE TYPESYSTEM_T_TYPE)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (BOOL LIST_TYPE NUM PAIR_TYPE STRING_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open presLang (default_tap_config tap_config)
open primTypes (prim_tenv)
open printingProg (printingProg_env_40)
open semanticPrimitives (Closure Conv TypeStamp sem_env stamp state store_v v)
open typeSystem (t type_env)

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def preslang_default_tap_config_1_v : v := (HOL.Aux.specPick fun x => PRESLANG_TAP_CONFIG_TYPE default_tap_config x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env empty_env (merge_env printingProg_env_40 init_env))
          (Con
            (some
              («namespace».Long (implode (lit "from_labProg"))
                («namespace».Short (implode (lit "Recordtypetap_config")))))
            [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con
              (some
                («namespace».Long (implode (lit "from_labProg"))
                  («namespace».Short (implode (lit "Recordtypetap_config")))))
              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]) →
          refs' = [])).val

end compiler_commonProg
