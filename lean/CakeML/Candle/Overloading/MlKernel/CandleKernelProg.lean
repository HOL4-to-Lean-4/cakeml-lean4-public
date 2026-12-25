import CakeML.Candle.Overloading.MlKernel.MlHolKernelFunsProg
import CakeML.Candle.Overloading.Monadic.HolKernelPmatch
import CakeML.Aux.M15PartC.Representations
import CakeML.Aux.M15PartC.KernelProgram

noncomputable section
open Classical
namespace overloading_candle_kernelProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ml_monad_translatorBase set_sep
open basisProg (basisProg_env_9)
open TextIOProg (raw_stdin_po)
open overloading_ml_hol_kernel_funsProg

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/- HOL4: Definition thm_to_string_def:
  thm_to_string (ctxt:update list) (th:thm) = «thm here!» -/
def thm_to_string (_ : List overloading_holSyntax.update) (_ : overloading_holKernel.thm) := mlit "thm here!"

/- HOL4: overloading_candle_kernelProg$@temp____thm_to_string_code____ -/
opaque temp_thm_to_string_code : ast.exp

/- HOL4: ⊢ thm_to_string_v =
  Closure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_142
          (merge_env ml_hol_kernel_funsProg_env_139
             (merge_env ml_hol_kernel_funsProg_env_138
                (merge_env ml_hol_kernel_funsProg_env_99
                   (merge_env ml_hol_kernel_funsProg_env_98
                      (merge_env ml_hol_kernel_funsProg_env_97
                         (merge_env ml_hol_kernel_funsProg_env_96
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_89
                                  (merge_env ml_hol_kernel_funsProg_env_88
                                     (merge_env ml_hol_kernel_funsProg_env_85
                                        (merge_env ml_hol_kernel_funsProg_env_81
                                           (merge_env ml_hol_kernel_funsProg_env_77
                                              (merge_env ml_hol_kernel_funsProg_env_65
                                                 (merge_env ml_hol_kernel_funsProg_env_53
                                                    (merge_env ml_hol_kernel_funsProg_env_50
                                                       (merge_env ml_hol_kernel_funsProg_env_49
                                                          (merge_env ml_hol_kernel_funsProg_env_42
                                                             (merge_env ml_hol_kernel_funsProg_env_35
                                                                (merge_env ml_hol_kernel_funsProg_env_30
                                                                   (merge_env ml_hol_kernel_funsProg_env_27
                                                                      (merge_env ml_hol_kernel_funsProg_env_26
                                                                         (merge_env ml_hol_kernel_funsProg_env_24
                                                                            (merge_env ml_hol_kernel_funsProg_env_21
                                                                               (merge_env ml_hol_kernel_funsProg_env_5
                                                                                  (merge_env basisProg_env_9 init_env)))))))))))))))))))))))))))
    «v1» (Fun «v2» (Lit (StrLit «thm here!»))) -/
def thm_to_string_v : v :=
  Closure
      (merge_env empty_env
         (merge_env ml_hol_kernel_funsProg_env_142
            (merge_env ml_hol_kernel_funsProg_env_139
               (merge_env ml_hol_kernel_funsProg_env_138
                  (merge_env ml_hol_kernel_funsProg_env_99
                     (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_97
                           (merge_env ml_hol_kernel_funsProg_env_96
                              (merge_env ml_hol_kernel_funsProg_env_91
                                 (merge_env ml_hol_kernel_funsProg_env_89
                                    (merge_env ml_hol_kernel_funsProg_env_88
                                       (merge_env ml_hol_kernel_funsProg_env_85
                                          (merge_env ml_hol_kernel_funsProg_env_81
                                             (merge_env ml_hol_kernel_funsProg_env_77
                                                (merge_env ml_hol_kernel_funsProg_env_65
                                                   (merge_env ml_hol_kernel_funsProg_env_53
                                                      (merge_env ml_hol_kernel_funsProg_env_50
                                                         (merge_env ml_hol_kernel_funsProg_env_49
                                                            (merge_env ml_hol_kernel_funsProg_env_42
                                                               (merge_env ml_hol_kernel_funsProg_env_35
                                                                  (merge_env ml_hol_kernel_funsProg_env_30
                                                                     (merge_env ml_hol_kernel_funsProg_env_27
                                                                        (merge_env ml_hol_kernel_funsProg_env_26
                                                                           (merge_env ml_hol_kernel_funsProg_env_24
                                                                              (merge_env ml_hol_kernel_funsProg_env_21
                                                                                 (merge_env ml_hol_kernel_funsProg_env_5
                                                                                    (merge_env basisProg_env_9 init_env)))))))))))))))))))))))))))
      (mlit "v1") (Fun (mlit "v2") (Lit (StrLit (mlit "thm here!"))))

/- HOL4: ⊢ candle_kernelProg_env = write «thm_to_string» thm_to_string_v empty_env -/
def candle_kernelProg_env : sem_env v :=
  write (mlit "thm_to_string") thm_to_string_v empty_env

/- HOL4: ⊢ Kernel_print_thm_v =
  Closure
    (merge_env empty_env
       (merge_env candle_kernelProg_env
          (merge_env ml_hol_kernel_funsProg_env_142
             (merge_env ml_hol_kernel_funsProg_env_139
                (merge_env ml_hol_kernel_funsProg_env_138
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_97
                            (merge_env ml_hol_kernel_funsProg_env_96
                               (merge_env ml_hol_kernel_funsProg_env_91
                                  (merge_env ml_hol_kernel_funsProg_env_89
                                     (merge_env ml_hol_kernel_funsProg_env_88
                                        (merge_env ml_hol_kernel_funsProg_env_85
                                           (merge_env ml_hol_kernel_funsProg_env_81
                                              (merge_env ml_hol_kernel_funsProg_env_77
                                                 (merge_env ml_hol_kernel_funsProg_env_65
                                                    (merge_env ml_hol_kernel_funsProg_env_53
                                                       (merge_env ml_hol_kernel_funsProg_env_50
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_42
                                                                (merge_env ml_hol_kernel_funsProg_env_35
                                                                   (merge_env ml_hol_kernel_funsProg_env_30
                                                                      (merge_env ml_hol_kernel_funsProg_env_27
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_24
                                                                               (merge_env ml_hol_kernel_funsProg_env_21
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_5
                                                                                     (merge_env basisProg_env_9 init_env))))))))))))))))))))))))))))
    «th»
    (Mat (Var (Short «th»))
       [(Pcon (SOME (Short «Sequent»)) [Pvar «tms»; Pvar «c»],
         Let (SOME «ctxt») (App Opapp [Var (Short «!»); Var (Short «the_context»)])
           (Let (SOME «str») (App Opapp [App Opapp [Var (Short «thm_to_string»); Var (Short «ctxt»)]; Var (Short «th»)])
              (Let (SOME « v0») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
                 (Let (SOME «arr»)
                    (App Opapp [App Opapp [Var (Long «Word8Array» (Short «array»)); Lit (IntLit 0)]; Var (Short « v0»)])
                    (App (FFI «kernel_ffi») [Var (Short «str»); Var (Short «arr»)])))))]) -/
def Kernel_print_thm_v : v :=
  Closure
      (merge_env empty_env
         (merge_env candle_kernelProg_env
            (merge_env ml_hol_kernel_funsProg_env_142
               (merge_env ml_hol_kernel_funsProg_env_139
                  (merge_env ml_hol_kernel_funsProg_env_138
                     (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                           (merge_env ml_hol_kernel_funsProg_env_97
                              (merge_env ml_hol_kernel_funsProg_env_96
                                 (merge_env ml_hol_kernel_funsProg_env_91
                                    (merge_env ml_hol_kernel_funsProg_env_89
                                       (merge_env ml_hol_kernel_funsProg_env_88
                                          (merge_env ml_hol_kernel_funsProg_env_85
                                             (merge_env ml_hol_kernel_funsProg_env_81
                                                (merge_env ml_hol_kernel_funsProg_env_77
                                                   (merge_env ml_hol_kernel_funsProg_env_65
                                                      (merge_env ml_hol_kernel_funsProg_env_53
                                                         (merge_env ml_hol_kernel_funsProg_env_50
                                                            (merge_env ml_hol_kernel_funsProg_env_49
                                                               (merge_env ml_hol_kernel_funsProg_env_42
                                                                  (merge_env ml_hol_kernel_funsProg_env_35
                                                                     (merge_env ml_hol_kernel_funsProg_env_30
                                                                        (merge_env ml_hol_kernel_funsProg_env_27
                                                                           (merge_env ml_hol_kernel_funsProg_env_26
                                                                              (merge_env ml_hol_kernel_funsProg_env_24
                                                                                 (merge_env ml_hol_kernel_funsProg_env_21
                                                                                    (merge_env
                                                                                       ml_hol_kernel_funsProg_env_5
                                                                                       (merge_env basisProg_env_9 init_env))))))))))))))))))))))))))))
      (mlit "th")
      (Mat (ast.Ident («namespace».Short (mlit "th")))
         [(Pcon (some («namespace».Short (mlit "Sequent"))) [Pvar (mlit "tms"), Pvar (mlit "c")],
           Let (some (mlit "ctxt")) (App Opapp [ast.Ident («namespace».Short (mlit "!")), ast.Ident («namespace».Short (mlit "the_context"))])
             (Let (some (mlit "str")) (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "thm_to_string")), ast.Ident («namespace».Short (mlit "ctxt"))], ast.Ident («namespace».Short (mlit "th"))])
                (Let (some (mlit " v0")) (App Opapp [ast.Ident («namespace».Long (mlit "Word8") («namespace».Short (mlit "fromInt"))), Lit (IntLit 0)])
                   (Let (some (mlit "arr"))
                      (App Opapp [App Opapp [ast.Ident («namespace».Long (mlit "Word8Array") («namespace».Short (mlit "array"))), Lit (IntLit 0)], ast.Ident («namespace».Short (mlit " v0"))])
                      (App (FFI (mlit "kernel_ffi")) [ast.Ident («namespace».Short (mlit "str")), ast.Ident («namespace».Short (mlit "arr"))])))))])

/- HOL4: ⊢ candle_kernelProg_env_0 = write «print_thm» Kernel_print_thm_v empty_env -/
def candle_kernelProg_env_0 : sem_env v :=
  write (mlit "print_thm") Kernel_print_thm_v empty_env

/- HOL4: ⊢ candle_kernelProg_env_1 = merge_env candle_kernelProg_env_0 ml_hol_kernel_funsProg_env_142 -/
def candle_kernelProg_env_1 : sem_env v :=
  merge_env candle_kernelProg_env_0 ml_hol_kernel_funsProg_env_142

/- HOL4: ⊢ candle_kernelProg_env_2 = merge_env candle_kernelProg_env_1 ml_hol_kernel_funsProg_env_138 -/
def candle_kernelProg_env_2 : sem_env v :=
  merge_env candle_kernelProg_env_1 ml_hol_kernel_funsProg_env_138

/- HOL4: ⊢ candle_kernelProg_env_3 = merge_env candle_kernelProg_env_2 ml_hol_kernel_funsProg_env_98 -/
def candle_kernelProg_env_3 : sem_env v :=
  merge_env candle_kernelProg_env_2 ml_hol_kernel_funsProg_env_98

/- HOL4: ⊢ candle_kernelProg_env_4 = merge_env candle_kernelProg_env_3 ml_hol_kernel_funsProg_env_96 -/
def candle_kernelProg_env_4 : sem_env v :=
  merge_env candle_kernelProg_env_3 ml_hol_kernel_funsProg_env_96

/- HOL4: ⊢ candle_kernelProg_env_5 = merge_env candle_kernelProg_env_4 ml_hol_kernel_funsProg_env_89 -/
def candle_kernelProg_env_5 : sem_env v :=
  merge_env candle_kernelProg_env_4 ml_hol_kernel_funsProg_env_89

/- HOL4: ⊢ candle_kernelProg_env_6 = merge_env candle_kernelProg_env_5 ml_hol_kernel_funsProg_env_85 -/
def candle_kernelProg_env_6 : sem_env v :=
  merge_env candle_kernelProg_env_5 ml_hol_kernel_funsProg_env_85

/- HOL4: ⊢ candle_kernelProg_env_7 = merge_env candle_kernelProg_env_6 ml_hol_kernel_funsProg_env_77 -/
def candle_kernelProg_env_7 : sem_env v :=
  merge_env candle_kernelProg_env_6 ml_hol_kernel_funsProg_env_77

/- HOL4: ⊢ candle_kernelProg_env_8 = merge_env candle_kernelProg_env_7 ml_hol_kernel_funsProg_env_53 -/
def candle_kernelProg_env_8 : sem_env v :=
  merge_env candle_kernelProg_env_7 ml_hol_kernel_funsProg_env_53

/- HOL4: ⊢ candle_kernelProg_env_9 = merge_env candle_kernelProg_env_8 ml_hol_kernel_funsProg_env_49 -/
def candle_kernelProg_env_9 : sem_env v :=
  merge_env candle_kernelProg_env_8 ml_hol_kernel_funsProg_env_49

/- HOL4: ⊢ candle_kernelProg_env_10 = merge_env candle_kernelProg_env_9 ml_hol_kernel_funsProg_env_35 -/
def candle_kernelProg_env_10 : sem_env v :=
  merge_env candle_kernelProg_env_9 ml_hol_kernel_funsProg_env_35

/- HOL4: ⊢ candle_kernelProg_env_11 = merge_env candle_kernelProg_env_10 ml_hol_kernel_funsProg_env_27 -/
def candle_kernelProg_env_11 : sem_env v :=
  merge_env candle_kernelProg_env_10 ml_hol_kernel_funsProg_env_27

/- HOL4: ⊢ candle_kernelProg_env_12 = merge_env candle_kernelProg_env_11 ml_hol_kernel_funsProg_env_24 -/
def candle_kernelProg_env_12 : sem_env v :=
  merge_env candle_kernelProg_env_11 ml_hol_kernel_funsProg_env_24

/- HOL4: ⊢ candle_kernelProg_env_13 = merge_env candle_kernelProg_env_12 ml_hol_kernel_funsProg_env_5 -/
def candle_kernelProg_env_13 : sem_env v :=
  merge_env candle_kernelProg_env_12 ml_hol_kernel_funsProg_env_5

/- HOL4: ⊢ candle_kernelProg_env_14 = write_mod «Kernel» candle_kernelProg_env_13 basisProg_env_9 -/
def candle_kernelProg_env_14 : sem_env v :=
  write_mod (mlit "Kernel") candle_kernelProg_env_13 basisProg_env_9

/- HOL4: ⊢ ∀ffi po.
    candle_init_state (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         Refv init_type_constants_v; Refv init_term_constants_v; Refv init_axioms_v; Refv init_context_v]; ffi := ffi;
      next_type_stamp := 47; next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := init_context_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def candle_init_state (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v],
    ffi := x.1, next_type_stamp := 47, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := init_context_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ⊢ candle_init_env = candle_kernelProg_env_14 -/
def candle_init_env : sem_env v :=
  candle_kernelProg_env_14

namespace Aux
/- HOL4: Closure env x b, Recclosure env fs f -/
def closureDec (name : mlstring) : v → ast.dec
  | Closure _ x b => Dlet NoLocs (Pvar name) (Fun x b)
  | Recclosure _ fs _ => Dletrec NoLocs fs
  | _ => Dletrec NoLocs []
end Aux

open Aux (closureDec)

/- HOL4: ⊢ Decls init_env (init_state ffi with ptr_eq_oracle := po) candle_code candle_init_env (candle_init_state (ffi,po))
write_cons «Tyapp» (2,TypeStamp «Tyapp» 41 1) (write_cons «Tyvar» (1,TypeStamp «Tyvar» 41 0) empty_env)
write_cons «Abs» (2,TypeStamp «Abs» 42 3) (write_cons «Comb» (2,TypeStamp «Comb» 42 2) (write_cons «Const» (2,TypeStamp «Const» 42 1) (write_cons «Var» (2,TypeStamp «Var» 42 0) ml_hol_kernel_funsProg_env)))
write_cons «Fail_1» (LENGTH [Atapp [] (Short «string»)],ExnStamp 11) ml_hol_kernel_funsProg_env_0
write_cons «Clash» (LENGTH [Atapp [] (Short «term»)],ExnStamp 12) ml_hol_kernel_funsProg_env_1
write_cons «Sequent» (2,TypeStamp «Sequent» 43 0) ml_hol_kernel_funsProg_env_2
write_cons «Newaxiom» (1,TypeStamp «Newaxiom» 44 4) (write_cons «Newconst» (2,TypeStamp «Newconst» 44 3) (write_cons «Newtype» (2,TypeStamp «Newtype» 44 2) (write_cons «Typedefn» (4,TypeStamp «Typedefn» 44 1) (write_cons «Constspec» (3,TypeStamp «Constspec» 44 0) ml_hol_kernel_funsProg_env_3))))
write_cons «Acyclic» (1,TypeStamp «Acyclic» 45 3) (write_cons «Maybe_cyclic» (0,TypeStamp «Maybe_cyclic» 45 2) (write_cons «Cyclic_step» (1,TypeStamp «Cyclic_step» 45 1) (write_cons «Non_comp_step» (1,TypeStamp «Non_comp_step» 45 0) ml_hol_kernel_funsProg_env_4)))
write «init_type_constants» init_type_constants_v empty_env
write «the_type_constants» the_type_constants ml_hol_kernel_funsProg_env_6
write «init_term_constants» init_term_constants_v ml_hol_kernel_funsProg_env_7
write «the_term_constants» the_term_constants ml_hol_kernel_funsProg_env_8
write «init_axioms» init_axioms_v ml_hol_kernel_funsProg_env_9
write «the_axioms» the_axioms ml_hol_kernel_funsProg_env_10
write «init_context» init_context_v ml_hol_kernel_funsProg_env_11
write «the_context» the_context ml_hol_kernel_funsProg_env_12
write «string_lt» string_lt_v ml_hol_kernel_funsProg_env_13
write «string_le» string_le_v ml_hol_kernel_funsProg_env_14
write «to_of_linearorder» to_of_linearorder_v ml_hol_kernel_funsProg_env_15
write «subset» subset_v ml_hol_kernel_funsProg_env_16
write «subtract» subtract_v ml_hol_kernel_funsProg_env_17
write «insert_1» insert_1_v ml_hol_kernel_funsProg_env_18
write «itlist» itlist_v ml_hol_kernel_funsProg_env_19
write «union_1» union_1_v ml_hol_kernel_funsProg_env_20
write «mk_vartype» mk_vartype_v empty_env
write «is_type» is_type_v ml_hol_kernel_funsProg_env_22
write «is_vartype» is_vartype_v ml_hol_kernel_funsProg_env_23
write «rev_assocd» rev_assocd_v empty_env
write «type_subst_aux» type_subst_v ml_hol_kernel_funsProg_env_25
write «type_subst» call_type_subst_v empty_env
write «alphavars» alphavars_v empty_env
write «raconv» raconv_v ml_hol_kernel_funsProg_env_28
write «aconv» aconv_v ml_hol_kernel_funsProg_env_29
write «is_var» is_var_v empty_env
write «is_const» is_const_v ml_hol_kernel_funsProg_env_31
write «is_abs» is_abs_v ml_hol_kernel_funsProg_env_32
write «is_comb» is_comb_v ml_hol_kernel_funsProg_env_33
write «mk_var» mk_var_v ml_hol_kernel_funsProg_env_34
write «frees_aux» frees_v empty_env
write «freesin_aux» freesin_v ml_hol_kernel_funsProg_env_36
write «vfree_in_aux» vfree_in_v ml_hol_kernel_funsProg_env_37
write «tyvars_aux» tyvars_v ml_hol_kernel_funsProg_env_38
write «type_vars_in_term_aux» type_vars_in_term_v ml_hol_kernel_funsProg_env_39
write «variant_aux» variant_v ml_hol_kernel_funsProg_env_40
write «variant» vsubst_aux_v ml_hol_kernel_funsProg_env_41
write «call_vfree_in» call_vfree_in_v empty_env
write «call_freesin» call_freesin_v ml_hol_kernel_funsProg_env_43
write «call_frees» call_frees_v ml_hol_kernel_funsProg_env_44
write «freesl» freesl_v ml_hol_kernel_funsProg_env_45
write «call_tyvars» call_tyvars_v ml_hol_kernel_funsProg_env_46
write «call_type_vars_in_term» call_type_vars_in_term_v ml_hol_kernel_funsProg_env_47
write «call_variant» call_variant_v ml_hol_kernel_funsProg_env_48
write «is_eq» is_eq_v empty_env
write «dest_thm» dest_thm_v empty_env
write «hyp» hyp_v ml_hol_kernel_funsProg_env_51
write «concl» concl_v ml_hol_kernel_funsProg_env_52
write «type_cmp» type_cmp_v (write «type_list_compare» type_list_compare_v empty_env)
write «term_cmp» term_cmp_v ml_hol_kernel_funsProg_env_54
write «codomain» codomain_v ml_hol_kernel_funsProg_env_55
write «typeof» typeof_v ml_hol_kernel_funsProg_env_56
write «ordav» ordav_v ml_hol_kernel_funsProg_env_57
write «orda» orda_v ml_hol_kernel_funsProg_env_58
write «term_remove» term_remove_v ml_hol_kernel_funsProg_env_59
write «term_union» term_union_v ml_hol_kernel_funsProg_env_60
write «try» try_v ml_hol_kernel_funsProg_env_61
write «assoc» assoc_v ml_hol_kernel_funsProg_env_62
write «map_1» map_1_v ml_hol_kernel_funsProg_env_63
write «forall» forall_v ml_hol_kernel_funsProg_env_64
write «dest_type» dest_type_v empty_env
write «dest_vartype» dest_vartype_v ml_hol_kernel_funsProg_env_66
write «dest_var» dest_var_v ml_hol_kernel_funsProg_env_67
write «dest_const» dest_const_v ml_hol_kernel_funsProg_env_68
write «dest_comb» dest_comb_v ml_hol_kernel_funsProg_env_69
write «dest_abs» dest_abs_v ml_hol_kernel_funsProg_env_70
write «rator» rator_v ml_hol_kernel_funsProg_env_71
write «rand» rand_v ml_hol_kernel_funsProg_env_72
write «dest_eq» dest_eq_v ml_hol_kernel_funsProg_env_73
write «mk_abs» mk_abs_v ml_hol_kernel_funsProg_env_74
write «get_type_arity» get_type_arity_v ml_hol_kernel_funsProg_env_75
write «mk_type» mk_type_v ml_hol_kernel_funsProg_env_76
write «mk_fun_ty» mk_fun_ty_v empty_env
write «type_of_aux» type_of_v ml_hol_kernel_funsProg_env_78
write «type_of» can_v ml_hol_kernel_funsProg_env_79
write «image» image_v ml_hol_kernel_funsProg_env_80
write «call_type_of» call_type_of_v empty_env
write «get_const_type» get_const_type_v ml_hol_kernel_funsProg_env_82
write «mk_comb» mk_comb_v ml_hol_kernel_funsProg_env_83
write «mk_const» mk_const_v ml_hol_kernel_funsProg_env_84
write «fdm» fdm_v empty_env
write «add_constants» add_constants_v ml_hol_kernel_funsProg_env_86
write «add_def» add_def_v ml_hol_kernel_funsProg_env_87
write «new_constant» new_constant_v empty_env
write «add_type» add_type_v empty_env
write «new_type_num» new_type_v ml_hol_kernel_funsProg_env_90
write «new_type» call_new_type_v empty_env
write «EQ_MP» eq_mp_v ml_hol_kernel_funsProg_env_92
write «ASSUME» assume_v ml_hol_kernel_funsProg_env_93
write «new_axiom» new_axiom_v ml_hol_kernel_funsProg_env_94
write «vsubst» vsubst_v ml_hol_kernel_funsProg_env_95
write «inst_aux» inst_aux_v empty_env
write «inst» inst_v empty_env
write «mk_eq» mk_eq_v empty_env
write «REFL» refl_v empty_env
write «TRANS» trans_v ml_hol_kernel_funsProg_env_100
write «MK_COMB» mk_comb_1_v ml_hol_kernel_funsProg_env_101
write «ABS» abs_1_v ml_hol_kernel_funsProg_env_102
write «BETA» beta_v ml_hol_kernel_funsProg_env_103
write «DEDUCT_ANTISYM_RULE» deduct_antisym_rule_v ml_hol_kernel_funsProg_env_104
write «new_specification» new_specification_v ml_hol_kernel_funsProg_env_105
write «new_basic_definition» new_basic_definition_v ml_hol_kernel_funsProg_env_106
write «instance_subst» instance_subst_v ml_hol_kernel_funsProg_env_107
write «is_reserved_name» is_reserved_name_v ml_hol_kernel_funsProg_env_108
write «check_overloads» check_overloads_v ml_hol_kernel_funsProg_env_109
write «wellformed_compute» wellformed_compute_v ml_hol_kernel_funsProg_env_110
write «alltypes_ty» alltypes_ty_v ml_hol_kernel_funsProg_env_111
write «alltypes» alltypes_v ml_hol_kernel_funsProg_env_112
write «allcinsts» allcinsts_v ml_hol_kernel_funsProg_env_113
write «replicate» replicate_v ml_hol_kernel_funsProg_env_114
write «dependency_compute» dependency_compute_v ml_hol_kernel_funsProg_env_115
write «max_list» max_list_v ml_hol_kernel_funsProg_env_116
write «normalise_tyvars_subst_alt» normalise_tyvars_subst_alt_v (write «normalise_tyvars_subst_alt_list» normalise_tyvars_subst_alt_list_v ml_hol_kernel_funsProg_env_117)
write «normalise_tyvars_rec» normalise_tyvars_rec_v ml_hol_kernel_funsProg_env_118
write «unify_types» unify_types_v ml_hol_kernel_funsProg_env_119
write «unify» unify_v ml_hol_kernel_funsProg_env_120
write «orth_ctxt_compute» orth_ctxt_compute_v ml_hol_kernel_funsProg_env_121
write «unify_lr» unify_lr_v ml_hol_kernel_funsProg_env_122
write «is_tyvar» is_tyvar_v ml_hol_kernel_funsProg_env_123
write «fv_alt» fv_alt_v ml_hol_kernel_funsProg_env_124
write «invertible_on» invertible_on_v ml_hol_kernel_funsProg_env_125
write_cons «Uncomposable» (0,TypeStamp «Uncomposable» 46 2) (write_cons «Ignore» (0,TypeStamp «Ignore» 46 1) (write_cons «Continue» (1,TypeStamp «Continue» 46 0) ml_hol_kernel_funsProg_env_126))
write «composable_one» composable_one_v ml_hol_kernel_funsProg_env_127
write «lr_type_subst» lr_type_subst_v ml_hol_kernel_funsProg_env_128
write «composable_step_compute» composable_step_compute_v ml_hol_kernel_funsProg_env_129
write «instance_lr_compute» instance_lr_compute_v ml_hol_kernel_funsProg_env_130
write «is_instance_lr_compute» is_instance_lr_compute_v ml_hol_kernel_funsProg_env_131
write «dep_step_compute» dep_step_compute_v ml_hol_kernel_funsProg_env_132
write «dep_steps_compute» dep_steps_compute_v ml_hol_kernel_funsProg_env_133
write «new_overloading_specification» new_overloading_specification_v ml_hol_kernel_funsProg_env_134
write «INST_TYPE» inst_type_v ml_hol_kernel_funsProg_env_135
write «INST» inst_1_v ml_hol_kernel_funsProg_env_136
write «new_basic_type_definition» new_basic_type_definition_v ml_hol_kernel_funsProg_env_137
write «list_to_hypset» list_to_hypset_v empty_env
write «axioms» axioms_v empty_env
write «types» types_v ml_hol_kernel_funsProg_env_140
write «constants» constants_v ml_hol_kernel_funsProg_env_141
write «thm_to_string» thm_to_string_v empty_env
write «print_thm» Kernel_print_thm_v empty_env
merge_env candle_kernelProg_env_0 ml_hol_kernel_funsProg_env_142
merge_env candle_kernelProg_env_1 ml_hol_kernel_funsProg_env_138
merge_env candle_kernelProg_env_2 ml_hol_kernel_funsProg_env_98
merge_env candle_kernelProg_env_3 ml_hol_kernel_funsProg_env_96
merge_env candle_kernelProg_env_4 ml_hol_kernel_funsProg_env_89
merge_env candle_kernelProg_env_5 ml_hol_kernel_funsProg_env_85
merge_env candle_kernelProg_env_6 ml_hol_kernel_funsProg_env_77
merge_env candle_kernelProg_env_7 ml_hol_kernel_funsProg_env_53
merge_env candle_kernelProg_env_8 ml_hol_kernel_funsProg_env_49
merge_env candle_kernelProg_env_9 ml_hol_kernel_funsProg_env_35
merge_env candle_kernelProg_env_10 ml_hol_kernel_funsProg_env_27
merge_env candle_kernelProg_env_11 ml_hol_kernel_funsProg_env_24
merge_env candle_kernelProg_env_12 ml_hol_kernel_funsProg_env_5
write_mod «Kernel» candle_kernelProg_env_13 basisProg_env_9 -/
def candle_code : List ast.dec :=
  let str := Atapp [] (Short (mlit "string"))
  let int := Atapp [] (Short (mlit "int"))
  let ty := Atapp [] (Short (mlit "type"))
  let tm := Atapp [] (Short (mlit "term"))
  let ls := fun t => Atapp [t] (Short (mlit "list"))
  let node := Atapp [ty,tm] (Short (mlit "sum"))
  let boolT := Atapp [] (Short (mlit "bool"))
  let comp := Dtype NoLocs [([],mlit "composability_result",[
    (mlit "Continue",[ls (Attup [ty,ty])]),(mlit "Ignore",[]),(mlit "Uncomposable",[])])]
  let block11 := Dlocal
    [closureDec (mlit "list_to_hypset") list_to_hypset_v]
    [closureDec (mlit "axioms") axioms_v,
    closureDec (mlit "types") types_v,
    closureDec (mlit "constants") constants_v,
    Dlocal [closureDec (mlit "thm_to_string") thm_to_string_v]
      [closureDec (mlit "print_thm") Kernel_print_thm_v]]
  let block10 := Dlocal
    [closureDec (mlit "mk_eq") mk_eq_v]
    [closureDec (mlit "REFL") refl_v,
    closureDec (mlit "TRANS") trans_v,
    closureDec (mlit "MK_COMB") mk_comb_1_v,
    closureDec (mlit "ABS") abs_1_v,
    closureDec (mlit "BETA") beta_v,
    closureDec (mlit "DEDUCT_ANTISYM_RULE") deduct_antisym_rule_v,
    closureDec (mlit "new_specification") new_specification_v,
    closureDec (mlit "new_basic_definition") new_basic_definition_v,
    closureDec (mlit "instance_subst") instance_subst_v,
    closureDec (mlit "is_reserved_name") is_reserved_name_v,
    closureDec (mlit "check_overloads") check_overloads_v,
    closureDec (mlit "wellformed_compute") wellformed_compute_v,
    closureDec (mlit "alltypes_ty") alltypes_ty_v,
    closureDec (mlit "alltypes") alltypes_v,
    closureDec (mlit "allcinsts") allcinsts_v,
    closureDec (mlit "replicate") replicate_v,
    closureDec (mlit "dependency_compute") dependency_compute_v,
    closureDec (mlit "max_list") max_list_v,
    closureDec (mlit "normalise_tyvars_subst_alt") normalise_tyvars_subst_alt_v,
    closureDec (mlit "normalise_tyvars_rec") normalise_tyvars_rec_v,
    closureDec (mlit "unify_types") unify_types_v,
    closureDec (mlit "unify") unify_v,
    closureDec (mlit "orth_ctxt_compute") orth_ctxt_compute_v,
    closureDec (mlit "unify_lr") unify_lr_v,
    closureDec (mlit "is_tyvar") is_tyvar_v,
    closureDec (mlit "fv_alt") fv_alt_v,
    closureDec (mlit "invertible_on") invertible_on_v,
    comp,
    closureDec (mlit "composable_one") composable_one_v,
    closureDec (mlit "lr_type_subst") lr_type_subst_v,
    closureDec (mlit "composable_step_compute") composable_step_compute_v,
    closureDec (mlit "instance_lr_compute") instance_lr_compute_v,
    closureDec (mlit "is_instance_lr_compute") is_instance_lr_compute_v,
    closureDec (mlit "dep_step_compute") dep_step_compute_v,
    closureDec (mlit "dep_steps_compute") dep_steps_compute_v,
    closureDec (mlit "new_overloading_specification") new_overloading_specification_v,
    closureDec (mlit "INST_TYPE") inst_type_v,
    closureDec (mlit "INST") inst_1_v,
    closureDec (mlit "new_basic_type_definition") new_basic_type_definition_v,
    block11]
  let block9 := Dlocal
    [closureDec (mlit "inst_aux") inst_aux_v]
    [closureDec (mlit "inst") inst_v,
    block10]
  let block8 := Dlocal
    [closureDec (mlit "add_type") add_type_v,
    closureDec (mlit "new_type_num") new_type_v]
    [closureDec (mlit "new_type") call_new_type_v,
    closureDec (mlit "EQ_MP") eq_mp_v,
    closureDec (mlit "ASSUME") assume_v,
    closureDec (mlit "new_axiom") new_axiom_v,
    closureDec (mlit "vsubst") vsubst_v,
    block9]
  let block7 := Dlocal
    [closureDec (mlit "fdm") fdm_v,
    closureDec (mlit "add_constants") add_constants_v,
    closureDec (mlit "add_def") add_def_v]
    [closureDec (mlit "new_constant") new_constant_v,
    block8]
  let block6 := Dlocal
    [closureDec (mlit "mk_fun_ty") mk_fun_ty_v,
    closureDec (mlit "type_of_aux") type_of_v,
    closureDec (mlit "type_of") can_v,
    closureDec (mlit "image") image_v]
    [closureDec (mlit "call_type_of") call_type_of_v,
    closureDec (mlit "get_const_type") get_const_type_v,
    closureDec (mlit "mk_comb") mk_comb_v,
    closureDec (mlit "mk_const") mk_const_v,
    block7]
  let block5 := Dlocal
    [closureDec (mlit "type_cmp") type_cmp_v,
    closureDec (mlit "term_cmp") term_cmp_v,
    closureDec (mlit "codomain") codomain_v,
    closureDec (mlit "typeof") typeof_v,
    closureDec (mlit "ordav") ordav_v,
    closureDec (mlit "orda") orda_v,
    closureDec (mlit "term_remove") term_remove_v,
    closureDec (mlit "term_union") term_union_v,
    closureDec (mlit "try") try_v,
    closureDec (mlit "assoc") assoc_v,
    closureDec (mlit "map_1") map_1_v,
    closureDec (mlit "forall") forall_v]
    [closureDec (mlit "dest_type") dest_type_v,
    closureDec (mlit "dest_vartype") dest_vartype_v,
    closureDec (mlit "dest_var") dest_var_v,
    closureDec (mlit "dest_const") dest_const_v,
    closureDec (mlit "dest_comb") dest_comb_v,
    closureDec (mlit "dest_abs") dest_abs_v,
    closureDec (mlit "rator") rator_v,
    closureDec (mlit "rand") rand_v,
    closureDec (mlit "dest_eq") dest_eq_v,
    closureDec (mlit "mk_abs") mk_abs_v,
    closureDec (mlit "get_type_arity") get_type_arity_v,
    closureDec (mlit "mk_type") mk_type_v,
    block6]
  let block4 := Dlocal
    [closureDec (mlit "is_eq") is_eq_v]
    [closureDec (mlit "dest_thm") dest_thm_v,
    closureDec (mlit "hyp") hyp_v,
    closureDec (mlit "concl") concl_v,
    block5]
  let block3 := Dlocal
    [closureDec (mlit "frees_aux") frees_v,
    closureDec (mlit "freesin_aux") freesin_v,
    closureDec (mlit "vfree_in_aux") vfree_in_v,
    closureDec (mlit "tyvars_aux") tyvars_v,
    closureDec (mlit "type_vars_in_term_aux") type_vars_in_term_v,
    closureDec (mlit "variant_aux") variant_v,
    closureDec (mlit "variant") vsubst_aux_v]
    [closureDec (mlit "call_vfree_in") call_vfree_in_v,
    closureDec (mlit "call_freesin") call_freesin_v,
    closureDec (mlit "call_frees") call_frees_v,
    closureDec (mlit "freesl") freesl_v,
    closureDec (mlit "call_tyvars") call_tyvars_v,
    closureDec (mlit "call_type_vars_in_term") call_type_vars_in_term_v,
    closureDec (mlit "call_variant") call_variant_v,
    block4]
  let block2 := Dlocal
    [closureDec (mlit "alphavars") alphavars_v,
    closureDec (mlit "raconv") raconv_v,
    closureDec (mlit "aconv") aconv_v]
    [closureDec (mlit "is_var") is_var_v,
    closureDec (mlit "is_const") is_const_v,
    closureDec (mlit "is_abs") is_abs_v,
    closureDec (mlit "is_comb") is_comb_v,
    closureDec (mlit "mk_var") mk_var_v,
    block3]
  let block1 := Dlocal
    [closureDec (mlit "rev_assocd") rev_assocd_v,
    closureDec (mlit "type_subst_aux") type_subst_v]
    [closureDec (mlit "type_subst") call_type_subst_v,
    block2]
  let block0 := Dlocal
    [Dlet NoLocs (Pvar (mlit "init_type_constants")) (Con (some (Short (mlit "::"))) [Con none [Lit (StrLit (mlit "bool")),Lit (IntLit 0)],Con (some (Short (mlit "::"))) [Con none [Lit (StrLit (mlit "fun")),Lit (IntLit 2)],Con (some (Short (mlit "[]"))) []]]),
    Dlet NoLocs (Pvar (mlit "the_type_constants")) (App Opref [ast.Ident (Short (mlit "init_type_constants"))]),
    Dlet NoLocs (Pvar (mlit "init_term_constants")) (Con (some (Short (mlit "::"))) [Con none [Lit (StrLit (mlit "=")),Con (some (Short (mlit "Tyapp"))) [Lit (StrLit (mlit "fun")),Con (some (Short (mlit "::"))) [Con (some (Short (mlit "Tyvar"))) [Lit (StrLit (mlit "A"))],Con (some (Short (mlit "::"))) [Con (some (Short (mlit "Tyapp"))) [Lit (StrLit (mlit "fun")),Con (some (Short (mlit "::"))) [Con (some (Short (mlit "Tyvar"))) [Lit (StrLit (mlit "A"))],Con (some (Short (mlit "::"))) [Con (some (Short (mlit "Tyapp"))) [Lit (StrLit (mlit "bool")),Con (some (Short (mlit "[]"))) []],Con (some (Short (mlit "[]"))) []]]],Con (some (Short (mlit "[]"))) []]]]],Con (some (Short (mlit "[]"))) []]),
    Dlet NoLocs (Pvar (mlit "the_term_constants")) (App Opref [ast.Ident (Short (mlit "init_term_constants"))]),
    Dlet NoLocs (Pvar (mlit "init_axioms")) (Con (some (Short (mlit "[]"))) []),
    Dlet NoLocs (Pvar (mlit "the_axioms")) (App Opref [ast.Ident (Short (mlit "init_axioms"))]),
    Dlet NoLocs (Pvar (mlit "init_context")) (Con (some (Short (mlit "::"))) [Con (some (Short (mlit "Newconst"))) [Lit (StrLit (mlit "=")),Con (some (Short (mlit "Tyapp"))) [Lit (StrLit (mlit "fun")),Con (some (Short (mlit "::"))) [Con (some (Short (mlit "Tyvar"))) [Lit (StrLit (mlit "A"))],Con (some (Short (mlit "::"))) [Con (some (Short (mlit "Tyapp"))) [Lit (StrLit (mlit "fun")),Con (some (Short (mlit "::"))) [Con (some (Short (mlit "Tyvar"))) [Lit (StrLit (mlit "A"))],Con (some (Short (mlit "::"))) [Con (some (Short (mlit "Tyapp"))) [Lit (StrLit (mlit "bool")),Con (some (Short (mlit "[]"))) []],Con (some (Short (mlit "[]"))) []]]],Con (some (Short (mlit "[]"))) []]]]],Con (some (Short (mlit "::"))) [Con (some (Short (mlit "Newtype"))) [Lit (StrLit (mlit "bool")),Lit (IntLit 0)],Con (some (Short (mlit "::"))) [Con (some (Short (mlit "Newtype"))) [Lit (StrLit (mlit "fun")),Lit (IntLit 2)],Con (some (Short (mlit "[]"))) []]]]),
    Dlet NoLocs (Pvar (mlit "the_context")) (App Opref [ast.Ident (Short (mlit "init_context"))]),
    closureDec (mlit "string_lt") string_lt_v,
    closureDec (mlit "string_le") string_le_v,
    closureDec (mlit "to_of_linearorder") to_of_linearorder_v,
    closureDec (mlit "subset") subset_v,
    closureDec (mlit "subtract") subtract_v,
    closureDec (mlit "insert_1") insert_1_v,
    closureDec (mlit "itlist") itlist_v,
    closureDec (mlit "union_1") union_1_v]
    [closureDec (mlit "mk_vartype") mk_vartype_v,
    closureDec (mlit "is_type") is_type_v,
    closureDec (mlit "is_vartype") is_vartype_v,
    block1]
  basisProg.basis ++ [Dmod (mlit "Kernel")
    [Dtype NoLocs [([],mlit "type",[(mlit "Tyvar",[str]),(mlit "Tyapp",[str,ls ty])])],
     Dtype NoLocs [([],mlit "term",[(mlit "Var",[str,ty]),(mlit "Const",[str,ty]),
        (mlit "Comb",[tm,tm]),(mlit "Abs",[tm,tm])])],
     Dexn NoLocs (mlit "Fail_1") [str], Dexn NoLocs (mlit "Clash") [tm],
     Dtype NoLocs [([],mlit "thm",[(mlit "Sequent",[ls tm,tm])])],
     Dtype NoLocs [([],mlit "update",[(mlit "Constspec",[boolT,ls (Attup [str,tm]),tm]),
       (mlit "Typedefn",[str,tm,str,str]),(mlit "Newtype",[str,int]),
       (mlit "Newconst",[str,ty]),(mlit "Newaxiom",[tm])])],
     Dtype NoLocs [([],mlit "ext_step",[
       (mlit "Non_comp_step",[Attup [node,Attup [node,Attup [node,node]]]]),
       (mlit "Cyclic_step",[Attup [node,Attup [node,node]]]),
       (mlit "Maybe_cyclic",[]),(mlit "Acyclic",[int])])], block0]]

/- HOL4: Decls init_env (init_state ffi with ptr_eq_oracle := po) candle_code candle_init_env (candle_init_state (ffi,po)) -/
theorem candle_prog_thm {α : Type} [Nonempty α] (ffi : ffi_state α) (po : Nat → Nat → Prop) :
    Decls init_env { init_state ffi with ptr_eq_oracle := po } candle_code candle_init_env
      (candle_init_state (ffi,po)) := by
  open Aux.M15PartC in
  dsimp only [candle_code]
  refine run_kernel (R := candle_kernelProg_env_13) ?_
  run_program ffi po candle_kernelProg_env_12

/- HOL4: EqualityType TYPE_TYPE -/
theorem EqualityType_TYPE_TYPE : EqualityType TYPE_TYPE := by
  exact Aux.M15PartC.type_equality

/- HOL4: EqualityType TERM_TYPE -/
theorem EqualityType_TERM_TYPE : EqualityType TERM_TYPE := by
  exact Aux.M15PartC.term_equality

/- HOL4: EqualityType THM_TYPE -/
theorem EqualityType_THM_TYPE : EqualityType THM_TYPE := by
  exact Aux.M15PartC.thm_equality

/- HOL4: EqualityType UPDATE_TYPE -/
theorem EqualityType_UPDATE_TYPE : EqualityType UPDATE_TYPE := by
  exact Aux.M15PartC.update_equality

/- HOL4: hypotheses: none
conclusion:
  (LIST_TYPE UPDATE_TYPE --> THM_TYPE --> STRING_TYPE) thm_to_string thm_to_string_v -/
theorem thm_to_string_v_thm :
    Arrow (LIST_TYPE UPDATE_TYPE) (Arrow THM_TYPE STRING_TYPE) thm_to_string thm_to_string_v := by
  mv [] <;> simp [thm_to_string]

end overloading_candle_kernelProg
