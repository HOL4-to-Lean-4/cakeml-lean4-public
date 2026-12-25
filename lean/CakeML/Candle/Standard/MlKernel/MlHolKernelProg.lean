import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg
import CakeML.Aux.M24PartD.Kernel
import CakeML.Aux.M24PartD.Replay
import CakeML.Candle.Standard.Monadic.HolKernelPmatch

noncomputable section
open Classical
namespace ml_hol_kernelProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ml_monad_translatorBase set_sep
open basisProg (basisProg_env_9)
open TextIOProg (raw_stdin_po)
open ml_hol_kernel_funsProg

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/- HOL4: mk_eq_1_v =
  Closure
    (merge_env ml_hol_kernel_funsProg_env_118
       (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
             (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                     (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                           (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                 (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                       (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                               (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env))))))))))))))))))))))))))
    «v11»
    (Mat (Var (Short «v11»))
       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
         App Opapp
           [App Opapp
              [App Opapp
                 [Var (Short «try»);
                  Fun «v8»
                    (Mat (Var (Short «v8»))
                       [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                         Let (SOME «v5») (App Opapp [Var (Short «type_of_aux»); Var (Short «v7»)])
                           (Let (SOME «v4»)
                              (App Opapp
                                 [Var (Short «mk_const»); Con NONE [Lit (StrLit «=»); Con (SOME (Short «[]»)) []]])
                              (Let (SOME «v3»)
                                 (App Opapp
                                    [App Opapp
                                       [Var (Short «inst»);
                                        Con (SOME (Short «::»))
                                          [Con NONE [Var (Short «v5»); Var (Short «aty»)]; Con (SOME (Short «[]»)) []]];
                                     Var (Short «v4»)])
                                 (Let (SOME «v2»)
                                    (App Opapp [Var (Short «mk_comb»); Con NONE [Var (Short «v3»); Var (Short «v7»)]])
                                    (Let (SOME «v1»)
                                       (App Opapp [Var (Short «mk_comb»); Con NONE [Var (Short «v2»); Var (Short «v6»)]])
                                       (Var (Short «v1»)))))))])]; Con NONE [Var (Short «v10»); Var (Short «v9»)]];
            Lit (StrLit «mk_eq»)])]) -/
def mk_eq_1_v : v :=
  Closure
      (merge_env ml_hol_kernel_funsProg_env_118
         (merge_env ml_hol_kernel_funsProg_env_115
            (merge_env ml_hol_kernel_funsProg_env_114
               (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                     (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                           (merge_env ml_hol_kernel_funsProg_env_93
                              (merge_env ml_hol_kernel_funsProg_env_91
                                 (merge_env ml_hol_kernel_funsProg_env_90
                                    (merge_env ml_hol_kernel_funsProg_env_87
                                       (merge_env ml_hol_kernel_funsProg_env_83
                                          (merge_env ml_hol_kernel_funsProg_env_76
                                             (merge_env ml_hol_kernel_funsProg_env_64
                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                   (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                         (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                               (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                     (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                           (merge_env ml_hol_kernel_funsProg_env_20
                                                                              (merge_env empty_env
                                                                                 (merge_env ml_hol_kernel_funsProg_env_4
                                                                                    init_env))))))))))))))))))))))))))
      (mlit "v11")
      (Mat (ast.Ident («namespace».Short (mlit "v11")))
         [(Pcon none [Pvar (mlit "v10"), Pvar (mlit "v9")],
           App Opapp
             [App Opapp
                [App Opapp
                   [ast.Ident («namespace».Short (mlit "try")),
                    Fun (mlit "v8")
                      (Mat (ast.Ident («namespace».Short (mlit "v8")))
                         [(Pcon none [Pvar (mlit "v7"), Pvar (mlit "v6")],
                           Let (some (mlit "v5")) (App Opapp [ast.Ident («namespace».Short (mlit "type_of_aux")), ast.Ident («namespace».Short (mlit "v7"))])
                             (Let (some (mlit "v4"))
                                (App Opapp
                                   [ast.Ident («namespace».Short (mlit "mk_const")), Con none [Lit (StrLit (mlit "=")), Con (some («namespace».Short (mlit "[]"))) []]])
                                (Let (some (mlit "v3"))
                                   (App Opapp
                                      [App Opapp
                                         [ast.Ident («namespace».Short (mlit "inst")),
                                          Con (some («namespace».Short (mlit "::")))
                                            [Con none [ast.Ident («namespace».Short (mlit "v5")), ast.Ident («namespace».Short (mlit "aty"))], Con (some («namespace».Short (mlit "[]"))) []]],
                                       ast.Ident («namespace».Short (mlit "v4"))])
                                   (Let (some (mlit "v2"))
                                      (App Opapp [ast.Ident («namespace».Short (mlit "mk_comb")), Con none [ast.Ident («namespace».Short (mlit "v3")), ast.Ident («namespace».Short (mlit "v7"))]])
                                      (Let (some (mlit "v1"))
                                         (App Opapp [ast.Ident («namespace».Short (mlit "mk_comb")), Con none [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "v6"))]])
                                         (ast.Ident («namespace».Short (mlit "v1"))))))))])], Con none [ast.Ident («namespace».Short (mlit "v10")), ast.Ident («namespace».Short (mlit "v9"))]],
              Lit (StrLit (mlit "mk_eq"))])])

/- HOL4: ∀ffi po.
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
      next_type_stamp := 45; next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := bty_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def candle_init_state (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0)), Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v],
    ffi := x.1, next_type_stamp := 45, next_exn_stamp := 13, eval_state := none,
    ptr_eq_oracle := bty_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ml_hol_kernelProg_env = write «mk_eq_1» mk_eq_1_v ml_hol_kernel_funsProg_env_118 -/
def ml_hol_kernelProg_env : sem_env v :=
  write (mlit "mk_eq_1") mk_eq_1_v ml_hol_kernel_funsProg_env_118

/- HOL4: aconv_1_v =
  Closure
    (merge_env ml_hol_kernelProg_env
       (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
             (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                     (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                           (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                 (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                       (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                               (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env))))))))))))))))))))))))))
    «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [App Opapp [Var (Short «raconv»); Con (SOME (Short «[]»)) []]; Var (Short «v1»)]; Var (Short «v2»)])) -/
def aconv_1_v : v :=
  Closure
      (merge_env ml_hol_kernelProg_env
         (merge_env ml_hol_kernel_funsProg_env_115
            (merge_env ml_hol_kernel_funsProg_env_114
               (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                     (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                           (merge_env ml_hol_kernel_funsProg_env_93
                              (merge_env ml_hol_kernel_funsProg_env_91
                                 (merge_env ml_hol_kernel_funsProg_env_90
                                    (merge_env ml_hol_kernel_funsProg_env_87
                                       (merge_env ml_hol_kernel_funsProg_env_83
                                          (merge_env ml_hol_kernel_funsProg_env_76
                                             (merge_env ml_hol_kernel_funsProg_env_64
                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                   (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                         (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                               (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                     (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                           (merge_env ml_hol_kernel_funsProg_env_20
                                                                              (merge_env empty_env
                                                                                 (merge_env ml_hol_kernel_funsProg_env_4
                                                                                    init_env))))))))))))))))))))))))))
      (mlit "v1")
      (Fun (mlit "v2")
         (App Opapp
            [App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "raconv")), Con (some («namespace».Short (mlit "[]"))) []], ast.Ident («namespace».Short (mlit "v1"))], ast.Ident («namespace».Short (mlit "v2"))]))

/- HOL4: ml_hol_kernelProg_env_0 = write «aconv_1» aconv_1_v ml_hol_kernelProg_env -/
def ml_hol_kernelProg_env_0 : sem_env v :=
  write (mlit "aconv_1") aconv_1_v ml_hol_kernelProg_env

/- HOL4: is_eq_1_v =
  Closure
    (merge_env ml_hol_kernelProg_env_0
       (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
             (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                     (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                           (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                 (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                       (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                               (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env))))))))))))))))))))))))))
    «v19»
    (Mat (Var (Short «v19»))
       [(Pcon (SOME (Short «Comb»))
           [Pcon (SOME (Short «Comb»)) [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v14»]; Pvar «v12»];
            Pvar «v11»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pvar «v18»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def is_eq_1_v : v :=
  Closure
      (merge_env ml_hol_kernelProg_env_0
         (merge_env ml_hol_kernel_funsProg_env_115
            (merge_env ml_hol_kernel_funsProg_env_114
               (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                     (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                           (merge_env ml_hol_kernel_funsProg_env_93
                              (merge_env ml_hol_kernel_funsProg_env_91
                                 (merge_env ml_hol_kernel_funsProg_env_90
                                    (merge_env ml_hol_kernel_funsProg_env_87
                                       (merge_env ml_hol_kernel_funsProg_env_83
                                          (merge_env ml_hol_kernel_funsProg_env_76
                                             (merge_env ml_hol_kernel_funsProg_env_64
                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                   (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                         (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                               (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                     (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                           (merge_env ml_hol_kernel_funsProg_env_20
                                                                              (merge_env empty_env
                                                                                 (merge_env ml_hol_kernel_funsProg_env_4
                                                                                    init_env))))))))))))))))))))))))))
      (mlit "v19")
      (Mat (ast.Ident («namespace».Short (mlit "v19")))
         [(Pcon (some («namespace».Short (mlit "Comb")))
             [Pcon (some («namespace».Short (mlit "Comb"))) [Pcon (some («namespace».Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v14")], Pvar (mlit "v12")],
              Pvar (mlit "v11")],App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]),
          (Pvar (mlit "v18"),App (Test (Compare ast.Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)])])

/- HOL4: ml_hol_kernelProg_env_1 = write «is_eq_1» is_eq_1_v ml_hol_kernelProg_env_0 -/
def ml_hol_kernelProg_env_1 : sem_env v :=
  write (mlit "is_eq_1") is_eq_1_v ml_hol_kernelProg_env_0

/- HOL4: mk_fun_ty_1_v =
  Closure
    (merge_env ml_hol_kernelProg_env_1
       (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
             (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                     (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                           (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                 (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                       (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                               (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env))))))))))))))))))))))))))
    «v1»
    (Fun «v2»
       (Con (SOME (Short «Tyapp»))
          [Lit (StrLit «fun»);
           Con (SOME (Short «::»))
             [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]])) -/
def mk_fun_ty_1_v : v :=
  Closure
      (merge_env ml_hol_kernelProg_env_1
         (merge_env ml_hol_kernel_funsProg_env_115
            (merge_env ml_hol_kernel_funsProg_env_114
               (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                     (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                           (merge_env ml_hol_kernel_funsProg_env_93
                              (merge_env ml_hol_kernel_funsProg_env_91
                                 (merge_env ml_hol_kernel_funsProg_env_90
                                    (merge_env ml_hol_kernel_funsProg_env_87
                                       (merge_env ml_hol_kernel_funsProg_env_83
                                          (merge_env ml_hol_kernel_funsProg_env_76
                                             (merge_env ml_hol_kernel_funsProg_env_64
                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                   (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                         (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                               (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                     (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                           (merge_env ml_hol_kernel_funsProg_env_20
                                                                              (merge_env empty_env
                                                                                 (merge_env ml_hol_kernel_funsProg_env_4
                                                                                    init_env))))))))))))))))))))))))))
      (mlit "v1")
      (Fun (mlit "v2")
         (Con (some («namespace».Short (mlit "Tyapp")))
            [Lit (StrLit (mlit "fun")),
             Con (some («namespace».Short (mlit "::")))
               [ast.Ident («namespace».Short (mlit "v1")), Con (some («namespace».Short (mlit "::"))) [ast.Ident («namespace».Short (mlit "v2")), Con (some («namespace».Short (mlit "[]"))) []]]]))

/- HOL4: ml_hol_kernelProg_env_2 = write «mk_fun_ty_1» mk_fun_ty_1_v ml_hol_kernelProg_env_1 -/
def ml_hol_kernelProg_env_2 : sem_env v :=
  write (mlit "mk_fun_ty_1") mk_fun_ty_1_v ml_hol_kernelProg_env_1

/- HOL4: sym_v =
  Closure
    (merge_env ml_hol_kernelProg_env_2
       (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
             (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                     (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                           (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                 (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                       (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                               (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env))))))))))))))))))))))))))
    «v21»
    (Mat (Var (Short «v21»))
       [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v20»; «v19»]),
         Mat (Var (Short «v19»))
           [(Pcon (SOME (Short «Comb»))
               [Pcon (SOME (Short «Comb»)) [Pcon (SOME (Short «Const»)) [Plit (StrLit «=»); Pvar «v14»]; Pvar «v12»];
                Pvar «v11»],
             Con (SOME (Short «Sequent»))
               [Var (Short «v20»);
                Con (SOME (Short «Comb»))
                  [Con (SOME (Short «Comb»))
                     [Con (SOME (Short «Const»)) [Lit (StrLit «=»); Var (Short «v14»)]; Var (Short «v11»)];
                   Var (Short «v12»)]]); (Pvar «v18»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «SYM»)]))])]) -/
def sym_v : v :=
  Closure
      (merge_env ml_hol_kernelProg_env_2
         (merge_env ml_hol_kernel_funsProg_env_115
            (merge_env ml_hol_kernel_funsProg_env_114
               (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                     (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                           (merge_env ml_hol_kernel_funsProg_env_93
                              (merge_env ml_hol_kernel_funsProg_env_91
                                 (merge_env ml_hol_kernel_funsProg_env_90
                                    (merge_env ml_hol_kernel_funsProg_env_87
                                       (merge_env ml_hol_kernel_funsProg_env_83
                                          (merge_env ml_hol_kernel_funsProg_env_76
                                             (merge_env ml_hol_kernel_funsProg_env_64
                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                   (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                         (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                               (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                     (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                           (merge_env ml_hol_kernel_funsProg_env_20
                                                                              (merge_env empty_env
                                                                                 (merge_env ml_hol_kernel_funsProg_env_4
                                                                                    init_env))))))))))))))))))))))))))
      (mlit "v21")
      (Mat (ast.Ident («namespace».Short (mlit "v21")))
         [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v20"), (mlit "v19")]),
           Mat (ast.Ident («namespace».Short (mlit "v19")))
             [(Pcon (some («namespace».Short (mlit "Comb")))
                 [Pcon (some («namespace».Short (mlit "Comb"))) [Pcon (some («namespace».Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v14")], Pvar (mlit "v12")],
                  Pvar (mlit "v11")],
               Con (some («namespace».Short (mlit "Sequent")))
                 [ast.Ident («namespace».Short (mlit "v20")),
                  Con (some («namespace».Short (mlit "Comb")))
                    [Con (some («namespace».Short (mlit "Comb")))
                       [Con (some («namespace».Short (mlit "Const"))) [Lit (StrLit (mlit "=")), ast.Ident («namespace».Short (mlit "v14"))], ast.Ident («namespace».Short (mlit "v11"))],
                     ast.Ident («namespace».Short (mlit "v12"))]]), (Pvar (mlit "v18"),Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "SYM"))]))])])

/- HOL4: ml_hol_kernelProg_env_3 = write «SYM» sym_v ml_hol_kernelProg_env_2 -/
def ml_hol_kernelProg_env_3 : sem_env v :=
  write (mlit "SYM") sym_v ml_hol_kernelProg_env_2

/- HOL4: prove_hyp_v =
  Closure
    (merge_env ml_hol_kernelProg_env_3
       (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
             (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                     (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                           (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                 (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                       (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                               (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env))))))))))))))))))))))))))
    «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v4»; «v3»]),
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v2»; «v1»]),
                Con (SOME (Short «Sequent»))
                  [App Opapp
                     [App Opapp [Var (Short «term_union»); Var (Short «v2»)];
                      App Opapp [App Opapp [Var (Short «term_remove»); Var (Short «v1»)]; Var (Short «v4»)]];
                   Var (Short «v3»)])])])) -/
def prove_hyp_v : v :=
  Closure
      (merge_env ml_hol_kernelProg_env_3
         (merge_env ml_hol_kernel_funsProg_env_115
            (merge_env ml_hol_kernel_funsProg_env_114
               (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                     (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                           (merge_env ml_hol_kernel_funsProg_env_93
                              (merge_env ml_hol_kernel_funsProg_env_91
                                 (merge_env ml_hol_kernel_funsProg_env_90
                                    (merge_env ml_hol_kernel_funsProg_env_87
                                       (merge_env ml_hol_kernel_funsProg_env_83
                                          (merge_env ml_hol_kernel_funsProg_env_76
                                             (merge_env ml_hol_kernel_funsProg_env_64
                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                   (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                         (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                               (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                     (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                           (merge_env ml_hol_kernel_funsProg_env_20
                                                                              (merge_env empty_env
                                                                                 (merge_env ml_hol_kernel_funsProg_env_4
                                                                                    init_env))))))))))))))))))))))))))
      (mlit "v6")
      (Fun (mlit "v5")
         (Mat (ast.Ident («namespace».Short (mlit "v6")))
            [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v4"), (mlit "v3")]),
              Mat (ast.Ident («namespace».Short (mlit "v5")))
                [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v2"), (mlit "v1")]),
                  Con (some («namespace».Short (mlit "Sequent")))
                    [App Opapp
                       [App Opapp [ast.Ident («namespace».Short (mlit "term_union")), ast.Ident («namespace».Short (mlit "v2"))],
                        App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "term_remove")), ast.Ident («namespace».Short (mlit "v1"))], ast.Ident («namespace».Short (mlit "v4"))]],
                     ast.Ident («namespace».Short (mlit "v3"))])])]))

/- HOL4: ml_hol_kernelProg_env_4 = write «PROVE_HYP» prove_hyp_v ml_hol_kernelProg_env_3 -/
def ml_hol_kernelProg_env_4 : sem_env v :=
  write (mlit "PROVE_HYP") prove_hyp_v ml_hol_kernelProg_env_3

/- HOL4: alpha_thm_v =
  Closure
    (merge_env ml_hol_kernelProg_env_4
       (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
             (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                     (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                           (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                 (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                       (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                               (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env))))))))))))))))))))))))))
    «v9»
    (Fun «v10»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v8»; «v7»]),
            Mat (Var (Short «v10»))
              [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                If (App Opapp [App Opapp [Var (Short «aconv_1»); Var (Short «v7»)]; Var (Short «v5»)])
                  (Let (SOME «v4»)
                     (App Opapp
                        [App Opapp [Var (Short «list_to_hypset_1»); Var (Short «v6»)]; Con (SOME (Short «[]»)) []])
                     (If
                        (App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «all»));
                               Fun «v1»
                                 (App Opapp
                                    [App Opapp
                                       [Var (Long «List» (Short «exists»));
                                        App Opapp [Var (Short «aconv_1»); Var (Short «v1»)]]; Var (Short «v4»)])];
                            Var (Short «v8»)])
                        (Let (SOME «v3»)
                           (App Opapp [App Opapp [Var (Short «map_1»); Var (Short «type_of_aux»)]; Var (Short «v4»)])
                           (If
                              (App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «all»));
                                     Fun «v2» (App Equality [Var (Short «v2»); Var (Short «bool_ty»)])];
                                  Var (Short «v3»)]) (Con (SOME (Short «Sequent»)) [Var (Short «v4»); Var (Short «v5»)])
                              (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «ALPHA_THM»)]))))
                        (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «ALPHA_THM»)]))))
                  (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «ALPHA_THM»)])))])])) -/
def alpha_thm_v : v :=
  Closure
      (merge_env ml_hol_kernelProg_env_4
         (merge_env ml_hol_kernel_funsProg_env_115
            (merge_env ml_hol_kernel_funsProg_env_114
               (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                     (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                           (merge_env ml_hol_kernel_funsProg_env_93
                              (merge_env ml_hol_kernel_funsProg_env_91
                                 (merge_env ml_hol_kernel_funsProg_env_90
                                    (merge_env ml_hol_kernel_funsProg_env_87
                                       (merge_env ml_hol_kernel_funsProg_env_83
                                          (merge_env ml_hol_kernel_funsProg_env_76
                                             (merge_env ml_hol_kernel_funsProg_env_64
                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                   (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                         (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                               (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                     (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                           (merge_env ml_hol_kernel_funsProg_env_20
                                                                              (merge_env empty_env
                                                                                 (merge_env ml_hol_kernel_funsProg_env_4
                                                                                    init_env))))))))))))))))))))))))))
      (mlit "v9")
      (Fun (mlit "v10")
         (Mat (ast.Ident («namespace».Short (mlit "v9")))
            [(Pcon (some («namespace».Short (mlit "Sequent"))) (MAP Pvar [(mlit "v8"), (mlit "v7")]),
              Mat (ast.Ident («namespace».Short (mlit "v10")))
                [(Pcon none [Pvar (mlit "v6"), Pvar (mlit "v5")],
                  If (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "aconv_1")), ast.Ident («namespace».Short (mlit "v7"))], ast.Ident («namespace».Short (mlit "v5"))])
                    (Let (some (mlit "v4"))
                       (App Opapp
                          [App Opapp [ast.Ident («namespace».Short (mlit "list_to_hypset_1")), ast.Ident («namespace».Short (mlit "v6"))], Con (some («namespace».Short (mlit "[]"))) []])
                       (If
                          (App Opapp
                             [App Opapp
                                [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "all"))),
                                 Fun (mlit "v1")
                                   (App Opapp
                                      [App Opapp
                                         [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "exists"))),
                                          App Opapp [ast.Ident («namespace».Short (mlit "aconv_1")), ast.Ident («namespace».Short (mlit "v1"))]], ast.Ident («namespace».Short (mlit "v4"))])],
                              ast.Ident («namespace».Short (mlit "v8"))])
                          (Let (some (mlit "v3"))
                             (App Opapp [App Opapp [ast.Ident («namespace».Short (mlit "map_1")), ast.Ident («namespace».Short (mlit "type_of_aux"))], ast.Ident («namespace».Short (mlit "v4"))])
                             (If
                                (App Opapp
                                   [App Opapp
                                      [ast.Ident («namespace».Long (mlit "List") («namespace».Short (mlit "all"))),
                                       Fun (mlit "v2") (App Equality [ast.Ident («namespace».Short (mlit "v2")), ast.Ident («namespace».Short (mlit "bool_ty"))])],
                                    ast.Ident («namespace».Short (mlit "v3"))]) (Con (some («namespace».Short (mlit "Sequent"))) [ast.Ident («namespace».Short (mlit "v4")), ast.Ident («namespace».Short (mlit "v5"))])
                                (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "ALPHA_THM"))]))))
                          (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "ALPHA_THM"))]))))
                    (Raise (Con (some («namespace».Short (mlit "Failure"))) [Lit (StrLit (mlit "ALPHA_THM"))])))])]))

/- HOL4: ml_hol_kernelProg_env_5 = write «ALPHA_THM» alpha_thm_v ml_hol_kernelProg_env_4 -/
def ml_hol_kernelProg_env_5 : sem_env v :=
  write (mlit "ALPHA_THM") alpha_thm_v ml_hol_kernelProg_env_4

/- HOL4: context_v =
  Closure
    (merge_env ml_hol_kernelProg_env_5
       (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
             (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                   (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                         (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                               (merge_env ml_hol_kernel_funsProg_env_90
                                  (merge_env ml_hol_kernel_funsProg_env_87
                                     (merge_env ml_hol_kernel_funsProg_env_83
                                        (merge_env ml_hol_kernel_funsProg_env_76
                                           (merge_env ml_hol_kernel_funsProg_env_64
                                              (merge_env ml_hol_kernel_funsProg_env_52
                                                 (merge_env ml_hol_kernel_funsProg_env_49
                                                    (merge_env ml_hol_kernel_funsProg_env_48
                                                       (merge_env ml_hol_kernel_funsProg_env_41
                                                          (merge_env ml_hol_kernel_funsProg_env_34
                                                             (merge_env ml_hol_kernel_funsProg_env_29
                                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                                   (merge_env ml_hol_kernel_funsProg_env_25
                                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                                         (merge_env ml_hol_kernel_funsProg_env_20
                                                                            (merge_env empty_env
                                                                               (merge_env ml_hol_kernel_funsProg_env_4
                                                                                  init_env))))))))))))))))))))))))))
    «v1» (App Opderef [Var (Short «the_context»)]) -/
def context_v : v :=
  Closure
      (merge_env ml_hol_kernelProg_env_5
         (merge_env ml_hol_kernel_funsProg_env_115
            (merge_env ml_hol_kernel_funsProg_env_114
               (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                     (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                           (merge_env ml_hol_kernel_funsProg_env_93
                              (merge_env ml_hol_kernel_funsProg_env_91
                                 (merge_env ml_hol_kernel_funsProg_env_90
                                    (merge_env ml_hol_kernel_funsProg_env_87
                                       (merge_env ml_hol_kernel_funsProg_env_83
                                          (merge_env ml_hol_kernel_funsProg_env_76
                                             (merge_env ml_hol_kernel_funsProg_env_64
                                                (merge_env ml_hol_kernel_funsProg_env_52
                                                   (merge_env ml_hol_kernel_funsProg_env_49
                                                      (merge_env ml_hol_kernel_funsProg_env_48
                                                         (merge_env ml_hol_kernel_funsProg_env_41
                                                            (merge_env ml_hol_kernel_funsProg_env_34
                                                               (merge_env ml_hol_kernel_funsProg_env_29
                                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                                     (merge_env ml_hol_kernel_funsProg_env_25
                                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                                           (merge_env ml_hol_kernel_funsProg_env_20
                                                                              (merge_env empty_env
                                                                                 (merge_env ml_hol_kernel_funsProg_env_4
                                                                                    init_env))))))))))))))))))))))))))
      (mlit "v1") (App Opderef [ast.Ident («namespace».Short (mlit "the_context"))])

/- HOL4: ml_hol_kernelProg_env_6 = write «context» context_v ml_hol_kernelProg_env_5 -/
def ml_hol_kernelProg_env_6 : sem_env v :=
  write (mlit "context") context_v ml_hol_kernelProg_env_5

/- HOL4: ml_hol_kernelProg_env_7 = merge_env ml_hol_kernelProg_env_6 ml_hol_kernel_funsProg_env_114 -/
def ml_hol_kernelProg_env_7 : sem_env v :=
  merge_env ml_hol_kernelProg_env_6 ml_hol_kernel_funsProg_env_114

/- HOL4: ml_hol_kernelProg_env_8 = merge_env ml_hol_kernelProg_env_7 ml_hol_kernel_funsProg_env_100 -/
def ml_hol_kernelProg_env_8 : sem_env v :=
  merge_env ml_hol_kernelProg_env_7 ml_hol_kernel_funsProg_env_100

/- HOL4: ml_hol_kernelProg_env_9 = merge_env ml_hol_kernelProg_env_8 ml_hol_kernel_funsProg_env_98 -/
def ml_hol_kernelProg_env_9 : sem_env v :=
  merge_env ml_hol_kernelProg_env_8 ml_hol_kernel_funsProg_env_98

/- HOL4: ml_hol_kernelProg_env_10 = merge_env ml_hol_kernelProg_env_9 ml_hol_kernel_funsProg_env_91 -/
def ml_hol_kernelProg_env_10 : sem_env v :=
  merge_env ml_hol_kernelProg_env_9 ml_hol_kernel_funsProg_env_91

/- HOL4: ml_hol_kernelProg_env_11 = merge_env ml_hol_kernelProg_env_10 ml_hol_kernel_funsProg_env_87 -/
def ml_hol_kernelProg_env_11 : sem_env v :=
  merge_env ml_hol_kernelProg_env_10 ml_hol_kernel_funsProg_env_87

/- HOL4: ml_hol_kernelProg_env_12 = merge_env ml_hol_kernelProg_env_11 ml_hol_kernel_funsProg_env_76 -/
def ml_hol_kernelProg_env_12 : sem_env v :=
  merge_env ml_hol_kernelProg_env_11 ml_hol_kernel_funsProg_env_76

/- HOL4: ml_hol_kernelProg_env_13 = merge_env ml_hol_kernelProg_env_12 ml_hol_kernel_funsProg_env_52 -/
def ml_hol_kernelProg_env_13 : sem_env v :=
  merge_env ml_hol_kernelProg_env_12 ml_hol_kernel_funsProg_env_52

/- HOL4: ml_hol_kernelProg_env_14 = merge_env ml_hol_kernelProg_env_13 ml_hol_kernel_funsProg_env_48 -/
def ml_hol_kernelProg_env_14 : sem_env v :=
  merge_env ml_hol_kernelProg_env_13 ml_hol_kernel_funsProg_env_48

/- HOL4: ml_hol_kernelProg_env_15 = merge_env ml_hol_kernelProg_env_14 ml_hol_kernel_funsProg_env_34 -/
def ml_hol_kernelProg_env_15 : sem_env v :=
  merge_env ml_hol_kernelProg_env_14 ml_hol_kernel_funsProg_env_34

/- HOL4: ml_hol_kernelProg_env_16 = merge_env ml_hol_kernelProg_env_15 ml_hol_kernel_funsProg_env_26 -/
def ml_hol_kernelProg_env_16 : sem_env v :=
  merge_env ml_hol_kernelProg_env_15 ml_hol_kernel_funsProg_env_26

/- HOL4: ml_hol_kernelProg_env_17 = merge_env ml_hol_kernelProg_env_16 ml_hol_kernel_funsProg_env_23 -/
def ml_hol_kernelProg_env_17 : sem_env v :=
  merge_env ml_hol_kernelProg_env_16 ml_hol_kernel_funsProg_env_23

/- HOL4: ml_hol_kernelProg_env_18 = merge_env ml_hol_kernelProg_env_17 empty_env -/
def ml_hol_kernelProg_env_18 : sem_env v :=
  merge_env ml_hol_kernelProg_env_17 empty_env

/- HOL4: ml_hol_kernelProg_env_19 = write_mod «Kernel» ml_hol_kernelProg_env_18 ml_hol_kernel_funsProg_env_4 -/
def ml_hol_kernelProg_env_19 : sem_env v :=
  write_mod (mlit "Kernel") ml_hol_kernelProg_env_18 ml_hol_kernel_funsProg_env_4

/- HOL4: candle_init_env = ml_hol_kernelProg_env_19 -/
def candle_init_env : sem_env v :=
  ml_hol_kernelProg_env_19

/- HOL4: ml_hol_kernelProg$@temp____sym_code____ -/
opaque temp_sym_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernelProg$@temp____prove_hyp_code____ -/
opaque temp_prove_hyp_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernelProg$@temp____mk_fun_ty_1_code____ -/
opaque temp_mk_fun_ty_1_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernelProg$@temp____mk_eq_1_code____ -/
opaque temp_mk_eq_1_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernelProg$@temp____is_eq_1_code____ -/
opaque temp_is_eq_1_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernelProg$@temp____context_code____ -/
opaque temp_context_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernelProg$@temp____alpha_thm_code____ -/
opaque temp_alpha_thm_code : ast.exp := ast.Lit (ast.IntLit 0)

/- HOL4: ml_hol_kernelProg$@temp____aconv_1_code____ -/
opaque temp_aconv_1_code : ast.exp := ast.Lit (ast.IntLit 0)

namespace Aux
/- HOL4: Dlet NoLocs (Pvar name) (Fun x body), Dletrec NoLocs funs -/
def closureDec (name : mlstring) : v → ast.dec
  | Closure _ x b => Dlet NoLocs (Pvar name) (Fun x b)
  | Recclosure _ fs _ => Dletrec NoLocs fs
  | _ => Dletrec NoLocs []
end Aux

open Aux (closureDec)

/- HOL4: Decls init_env (init_state ffi with ptr_eq_oracle := po) candle_code candle_init_env (candle_init_state (ffi,po))
ml_hol_kernel_funsProg_env_5 = write «init_type_constants» init_type_constants_v empty_env
ml_hol_kernel_funsProg_env_6 = write «the_type_constants» the_type_constants ml_hol_kernel_funsProg_env_5
ml_hol_kernel_funsProg_env_7 = write «init_term_constants» init_term_constants_v ml_hol_kernel_funsProg_env_6
ml_hol_kernel_funsProg_env_8 = write «the_term_constants» the_term_constants ml_hol_kernel_funsProg_env_7
ml_hol_kernel_funsProg_env_9 = write «init_axioms» init_axioms_v ml_hol_kernel_funsProg_env_8
ml_hol_kernel_funsProg_env_10 = write «the_axioms» the_axioms ml_hol_kernel_funsProg_env_9
ml_hol_kernel_funsProg_env_11 = write «init_context» init_context_v ml_hol_kernel_funsProg_env_10
ml_hol_kernel_funsProg_env_12 = write «the_context» the_context ml_hol_kernel_funsProg_env_11
ml_hol_kernel_funsProg_env_13 = write «string_lt» string_lt_v ml_hol_kernel_funsProg_env_12
ml_hol_kernel_funsProg_env_14 = write «string_le» string_le_v ml_hol_kernel_funsProg_env_13
ml_hol_kernel_funsProg_env_15 = write «to_of_linearorder» to_of_linearorder_v ml_hol_kernel_funsProg_env_14
ml_hol_kernel_funsProg_env_16 = write «subset» subset_v ml_hol_kernel_funsProg_env_15
ml_hol_kernel_funsProg_env_17 = write «subtract» subtract_v ml_hol_kernel_funsProg_env_16
ml_hol_kernel_funsProg_env_18 = write «insert_1» insert_1_v ml_hol_kernel_funsProg_env_17
ml_hol_kernel_funsProg_env_19 = write «itlist» itlist_v ml_hol_kernel_funsProg_env_18
ml_hol_kernel_funsProg_env_20 = write «union_1» union_1_v ml_hol_kernel_funsProg_env_19
ml_hol_kernel_funsProg_env_21 = write «mk_vartype» mk_vartype_v empty_env
ml_hol_kernel_funsProg_env_22 = write «is_type» is_type_v ml_hol_kernel_funsProg_env_21
ml_hol_kernel_funsProg_env_23 = write «is_vartype» is_vartype_v ml_hol_kernel_funsProg_env_22
ml_hol_kernel_funsProg_env_24 = write «rev_assocd» rev_assocd_v empty_env
ml_hol_kernel_funsProg_env_25 = write «type_subst_aux» type_subst_v ml_hol_kernel_funsProg_env_24
ml_hol_kernel_funsProg_env_26 = write «type_subst» call_type_subst_v empty_env
ml_hol_kernel_funsProg_env_27 = write «alphavars» alphavars_v empty_env
ml_hol_kernel_funsProg_env_28 = write «raconv» raconv_v ml_hol_kernel_funsProg_env_27
ml_hol_kernel_funsProg_env_29 = write «aconv» aconv_v ml_hol_kernel_funsProg_env_28
ml_hol_kernel_funsProg_env_30 = write «is_var» is_var_v empty_env
ml_hol_kernel_funsProg_env_31 = write «is_const» is_const_v ml_hol_kernel_funsProg_env_30
ml_hol_kernel_funsProg_env_32 = write «is_abs» is_abs_v ml_hol_kernel_funsProg_env_31
ml_hol_kernel_funsProg_env_33 = write «is_comb» is_comb_v ml_hol_kernel_funsProg_env_32
ml_hol_kernel_funsProg_env_34 = write «mk_var» mk_var_v ml_hol_kernel_funsProg_env_33
ml_hol_kernel_funsProg_env_35 = write «frees_aux» frees_v empty_env
ml_hol_kernel_funsProg_env_36 = write «freesin_aux» freesin_v ml_hol_kernel_funsProg_env_35
ml_hol_kernel_funsProg_env_37 = write «vfree_in_aux» vfree_in_v ml_hol_kernel_funsProg_env_36
ml_hol_kernel_funsProg_env_38 = write «tyvars_aux» tyvars_v ml_hol_kernel_funsProg_env_37
ml_hol_kernel_funsProg_env_39 = write «type_vars_in_term_aux» type_vars_in_term_v ml_hol_kernel_funsProg_env_38
ml_hol_kernel_funsProg_env_40 = write «variant_aux» variant_v ml_hol_kernel_funsProg_env_39
ml_hol_kernel_funsProg_env_41 = write «variant» vsubst_aux_v ml_hol_kernel_funsProg_env_40
ml_hol_kernel_funsProg_env_42 = write «call_vfree_in» call_vfree_in_v empty_env
ml_hol_kernel_funsProg_env_43 = write «call_freesin» call_freesin_v ml_hol_kernel_funsProg_env_42
ml_hol_kernel_funsProg_env_44 = write «call_frees» call_frees_v ml_hol_kernel_funsProg_env_43
ml_hol_kernel_funsProg_env_45 = write «freesl» freesl_v ml_hol_kernel_funsProg_env_44
ml_hol_kernel_funsProg_env_46 = write «call_tyvars» call_tyvars_v ml_hol_kernel_funsProg_env_45
ml_hol_kernel_funsProg_env_47 = write «call_type_vars_in_term» call_type_vars_in_term_v ml_hol_kernel_funsProg_env_46
ml_hol_kernel_funsProg_env_48 = write «call_variant» call_variant_v ml_hol_kernel_funsProg_env_47
ml_hol_kernel_funsProg_env_49 = write «is_eq» is_eq_v empty_env
ml_hol_kernel_funsProg_env_50 = write «dest_thm» dest_thm_v empty_env
ml_hol_kernel_funsProg_env_51 = write «hyp» hyp_v ml_hol_kernel_funsProg_env_50
ml_hol_kernel_funsProg_env_52 = write «concl» concl_v ml_hol_kernel_funsProg_env_51
ml_hol_kernel_funsProg_env_53 = write «type_cmp» type_cmp_v (write «type_list_compare» type_list_compare_v empty_env)
ml_hol_kernel_funsProg_env_54 = write «term_cmp» term_cmp_v ml_hol_kernel_funsProg_env_53
ml_hol_kernel_funsProg_env_55 = write «codomain» codomain_v ml_hol_kernel_funsProg_env_54
ml_hol_kernel_funsProg_env_56 = write «typeof» typeof_v ml_hol_kernel_funsProg_env_55
ml_hol_kernel_funsProg_env_57 = write «ordav» ordav_v ml_hol_kernel_funsProg_env_56
ml_hol_kernel_funsProg_env_58 = write «orda» orda_v ml_hol_kernel_funsProg_env_57
ml_hol_kernel_funsProg_env_59 = write «term_remove» term_remove_v ml_hol_kernel_funsProg_env_58
ml_hol_kernel_funsProg_env_60 = write «term_union» term_union_v ml_hol_kernel_funsProg_env_59
ml_hol_kernel_funsProg_env_61 = write «try» try_v ml_hol_kernel_funsProg_env_60
ml_hol_kernel_funsProg_env_62 = write «assoc» assoc_v ml_hol_kernel_funsProg_env_61
ml_hol_kernel_funsProg_env_63 = write «map_1» map_1_v ml_hol_kernel_funsProg_env_62
ml_hol_kernel_funsProg_env_64 = write «forall» forall_v ml_hol_kernel_funsProg_env_63
ml_hol_kernel_funsProg_env_65 = write «dest_type» dest_type_v empty_env
ml_hol_kernel_funsProg_env_66 = write «dest_vartype» dest_vartype_v ml_hol_kernel_funsProg_env_65
ml_hol_kernel_funsProg_env_67 = write «dest_var» dest_var_v ml_hol_kernel_funsProg_env_66
ml_hol_kernel_funsProg_env_68 = write «dest_const» dest_const_v ml_hol_kernel_funsProg_env_67
ml_hol_kernel_funsProg_env_69 = write «dest_comb» dest_comb_v ml_hol_kernel_funsProg_env_68
ml_hol_kernel_funsProg_env_70 = write «dest_abs» dest_abs_v ml_hol_kernel_funsProg_env_69
ml_hol_kernel_funsProg_env_71 = write «rator» rator_v ml_hol_kernel_funsProg_env_70
ml_hol_kernel_funsProg_env_72 = write «rand» rand_v ml_hol_kernel_funsProg_env_71
ml_hol_kernel_funsProg_env_73 = write «dest_eq» dest_eq_v ml_hol_kernel_funsProg_env_72
ml_hol_kernel_funsProg_env_74 = write «mk_abs» mk_abs_v ml_hol_kernel_funsProg_env_73
ml_hol_kernel_funsProg_env_75 = write «get_type_arity» get_type_arity_v ml_hol_kernel_funsProg_env_74
ml_hol_kernel_funsProg_env_76 = write «mk_type» mk_type_v ml_hol_kernel_funsProg_env_75
ml_hol_kernel_funsProg_env_77 = write «bool_ty» bool_ty_v empty_env
ml_hol_kernel_funsProg_env_78 = write «mk_fun_ty» mk_fun_ty_v ml_hol_kernel_funsProg_env_77
ml_hol_kernel_funsProg_env_79 = write «aty» aty_v ml_hol_kernel_funsProg_env_78
ml_hol_kernel_funsProg_env_80 = write «bty» bty_v ml_hol_kernel_funsProg_env_79
ml_hol_kernel_funsProg_env_81 = write «type_of_aux» type_of_v ml_hol_kernel_funsProg_env_80
ml_hol_kernel_funsProg_env_82 = write «type_of» can_v ml_hol_kernel_funsProg_env_81
ml_hol_kernel_funsProg_env_83 = write «image» image_v ml_hol_kernel_funsProg_env_82
ml_hol_kernel_funsProg_env_84 = write «call_type_of» call_type_of_v empty_env
ml_hol_kernel_funsProg_env_85 = write «get_const_type» get_const_type_v ml_hol_kernel_funsProg_env_84
ml_hol_kernel_funsProg_env_86 = write «mk_comb» mk_comb_v ml_hol_kernel_funsProg_env_85
ml_hol_kernel_funsProg_env_87 = write «mk_const» mk_const_v ml_hol_kernel_funsProg_env_86
ml_hol_kernel_funsProg_env_88 = write «check_for_dups» check_for_dups_v empty_env
ml_hol_kernel_funsProg_env_89 = write «add_constants» add_constants_v ml_hol_kernel_funsProg_env_88
ml_hol_kernel_funsProg_env_90 = write «add_def» add_def_v ml_hol_kernel_funsProg_env_89
ml_hol_kernel_funsProg_env_91 = write «new_constant» new_constant_v empty_env
ml_hol_kernel_funsProg_env_92 = write «add_type» add_type_v empty_env
ml_hol_kernel_funsProg_env_93 = write «new_type_num» new_type_v ml_hol_kernel_funsProg_env_92
ml_hol_kernel_funsProg_env_94 = write «new_type» call_new_type_v empty_env
ml_hol_kernel_funsProg_env_95 = write «EQ_MP» eq_mp_v ml_hol_kernel_funsProg_env_94
ml_hol_kernel_funsProg_env_96 = write «ASSUME» assume_v ml_hol_kernel_funsProg_env_95
ml_hol_kernel_funsProg_env_97 = write «new_axiom» new_axiom_v ml_hol_kernel_funsProg_env_96
ml_hol_kernel_funsProg_env_98 = write «vsubst» vsubst_v ml_hol_kernel_funsProg_env_97
ml_hol_kernel_funsProg_env_99 = write «inst_aux» inst_aux_v empty_env
ml_hol_kernel_funsProg_env_100 = write «inst» inst_v empty_env
ml_hol_kernel_funsProg_env_101 = write «safe_mk_eq» safe_mk_eq_v empty_env
ml_hol_kernel_funsProg_env_102 = write «mk_eq» mk_eq_v ml_hol_kernel_funsProg_env_101
ml_hol_kernel_funsProg_env_103 = write «list_to_hypset» list_to_hypset_v ml_hol_kernel_funsProg_env_102
ml_hol_kernel_funsProg_env_104 = write «REFL» refl_v empty_env
ml_hol_kernel_funsProg_env_105 = write «TRANS» trans_v ml_hol_kernel_funsProg_env_104
ml_hol_kernel_funsProg_env_106 = write «MK_COMB» mk_comb_1_v ml_hol_kernel_funsProg_env_105
ml_hol_kernel_funsProg_env_107 = write «ABS» abs_v ml_hol_kernel_funsProg_env_106
ml_hol_kernel_funsProg_env_108 = write «BETA» beta_v ml_hol_kernel_funsProg_env_107
ml_hol_kernel_funsProg_env_109 = write «DEDUCT_ANTISYM_RULE» deduct_antisym_rule_v ml_hol_kernel_funsProg_env_108
ml_hol_kernel_funsProg_env_110 = write «new_specification» new_specification_v ml_hol_kernel_funsProg_env_109
ml_hol_kernel_funsProg_env_111 = write «new_basic_definition» new_basic_definition_v ml_hol_kernel_funsProg_env_110
ml_hol_kernel_funsProg_env_112 = write «INST_TYPE» inst_type_v ml_hol_kernel_funsProg_env_111
ml_hol_kernel_funsProg_env_113 = write «INST» inst_1_v ml_hol_kernel_funsProg_env_112
ml_hol_kernel_funsProg_env_114 =
  write «new_basic_type_definition» new_basic_type_definition_v ml_hol_kernel_funsProg_env_113
ml_hol_kernel_funsProg_env_115 = write «list_to_hypset_1» list_to_hypset_1_v empty_env
ml_hol_kernel_funsProg_env_116 = write «axioms» axioms_v empty_env
ml_hol_kernel_funsProg_env_117 = write «types» types_v ml_hol_kernel_funsProg_env_116
ml_hol_kernel_funsProg_env_118 = write «constants» constants_v ml_hol_kernel_funsProg_env_117
ml_hol_kernelProg_env = write «mk_eq_1» mk_eq_1_v ml_hol_kernel_funsProg_env_118
ml_hol_kernelProg_env_0 = write «aconv_1» aconv_1_v ml_hol_kernelProg_env
ml_hol_kernelProg_env_1 = write «is_eq_1» is_eq_1_v ml_hol_kernelProg_env_0
ml_hol_kernelProg_env_2 = write «mk_fun_ty_1» mk_fun_ty_1_v ml_hol_kernelProg_env_1
ml_hol_kernelProg_env_3 = write «SYM» sym_v ml_hol_kernelProg_env_2
ml_hol_kernelProg_env_4 = write «PROVE_HYP» prove_hyp_v ml_hol_kernelProg_env_3
ml_hol_kernelProg_env_5 = write «ALPHA_THM» alpha_thm_v ml_hol_kernelProg_env_4
ml_hol_kernelProg_env_6 = write «context» context_v ml_hol_kernelProg_env_5 -/
def candle_code : List ast.dec :=
  let str := Atapp [] (Short (mlit "string"))
  let int := Atapp [] (Short (mlit "int"))
  let ty := Atapp [] (Short (mlit "type"))
  let tm := Atapp [] (Short (mlit "term"))
  let ls := fun t => Atapp [t] (Short (mlit "list"))
  let block11 := Dlocal
    [closureDec (mlit "list_to_hypset_1") list_to_hypset_1_v]
    [closureDec (mlit "axioms") axioms_v,
    closureDec (mlit "types") types_v,
    closureDec (mlit "constants") constants_v,
    closureDec (mlit "mk_eq_1") mk_eq_1_v,
    closureDec (mlit "aconv_1") aconv_1_v,
    closureDec (mlit "is_eq_1") is_eq_1_v,
    closureDec (mlit "mk_fun_ty_1") mk_fun_ty_1_v,
    closureDec (mlit "SYM") sym_v,
    closureDec (mlit "PROVE_HYP") prove_hyp_v,
    closureDec (mlit "ALPHA_THM") alpha_thm_v,
    closureDec (mlit "context") context_v]
  let block10 := Dlocal
    [closureDec (mlit "safe_mk_eq") safe_mk_eq_v,
    closureDec (mlit "mk_eq") mk_eq_v,
    closureDec (mlit "list_to_hypset") list_to_hypset_v]
    [closureDec (mlit "REFL") refl_v,
    closureDec (mlit "TRANS") trans_v,
    closureDec (mlit "MK_COMB") mk_comb_1_v,
    closureDec (mlit "ABS") abs_1_v,
    closureDec (mlit "BETA") beta_v,
    closureDec (mlit "DEDUCT_ANTISYM_RULE") deduct_antisym_rule_v,
    closureDec (mlit "new_specification") new_specification_v,
    closureDec (mlit "new_basic_definition") new_basic_definition_v,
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
    [closureDec (mlit "check_for_dups") check_for_dups_v,
    closureDec (mlit "add_constants") add_constants_v,
    closureDec (mlit "add_def") add_def_v]
    [closureDec (mlit "new_constant") new_constant_v,
    block8]
  let block6 := Dlocal
    [Dlet NoLocs (Pvar (mlit "bool_ty")) (Con (some (Short (mlit "Tyapp"))) [Lit (StrLit (mlit "bool")),Con (some (Short (mlit "[]"))) []]),
    closureDec (mlit "mk_fun_ty") mk_fun_ty_v,
    Dlet NoLocs (Pvar (mlit "aty")) (Con (some (Short (mlit "Tyvar"))) [Lit (StrLit (mlit "A"))]),
    Dlet NoLocs (Pvar (mlit "bty")) (Con (some (Short (mlit "Tyvar"))) [Lit (StrLit (mlit "B"))]),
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
    Dlet NoLocs (Pvar (mlit "init_axioms")) (Mat (Con (some (Short (mlit "::"))) [Con (some (Short (mlit "Sequent"))) [Con (some (Short (mlit "[]"))) [],Con (some (Short (mlit "Var"))) [Lit (StrLit (mlit "")),Con (some (Short (mlit "Tyvar"))) [Lit (StrLit (mlit ""))]]],Con (some (Short (mlit "[]"))) []]) [(Pcon (some (Short (mlit "[]"))) [],Con (some (Short (mlit "[]"))) []),(Pcon (some (Short (mlit "::"))) [Pvar (mlit "v2"),Pvar (mlit "v1")],ast.Ident (Short (mlit "v1")))]),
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
  basisProg.basis ++
    [Dtype NoLocs [([],mlit "type",[(mlit "Tyvar",[str]),(mlit "Tyapp",[str,ls ty])])],
     Dtype NoLocs [([],mlit "term",[(mlit "Var",[str,ty]),(mlit "Const",[str,ty]),
        (mlit "Comb",[tm,tm]),(mlit "Abs",[tm,tm])])],
     Dtype NoLocs [([],mlit "thm",[(mlit "Sequent",[ls tm,tm])])],
     Dexn NoLocs (mlit "Failure") [str], Dexn NoLocs (mlit "Clash") [tm],
     Dtype NoLocs [([],mlit "update",[(mlit "Constspec",[ls (Attup [str,tm]),tm]),
       (mlit "Typedefn",[str,tm,str,str]),(mlit "Newtype",[str,int]),
       (mlit "Newconst",[str,ty]),(mlit "Newaxiom",[tm])])],
     Dtabbrev NoLocs [] (mlit "hol_type") ty, Dmod (mlit "Kernel") [block0]]

/- HOL4: ⊢ Decls init_env (init_state ffi with ptr_eq_oracle := po) candle_code candle_init_env (candle_init_state (ffi,po)) -/
theorem candle_prog_thm {α : Type} (ffi : ffi_state α) (po : Nat → Nat → Prop) :
    Decls init_env { init_state ffi with ptr_eq_oracle := po } candle_code candle_init_env
      (candle_init_state (ffi,po)) := by
  open Aux.M24PartD in
  unfold candle_code
  refine (?_ : Rest init_env (basisProg.basisProg_st_0 (ffi,po)) basisProg_env_9 _ candle_init_env
    (candle_init_state (ffi,po))) _ _ (basisProg.basis_Decls_thm ffi po)
  refine restType ml_hol_kernel_funsProg_env rfl rfl ?_
  refine restType ml_hol_kernel_funsProg_env_0 rfl rfl ?_
  refine restType ml_hol_kernel_funsProg_env_1 rfl rfl ?_
  refine restExn ml_hol_kernel_funsProg_env_2 rfl ?_
  refine restExn ml_hol_kernel_funsProg_env_3 rfl ?_
  refine restType ml_hol_kernel_funsProg_env_4 rfl rfl ?_
  refine restAbbrev ?_
  refine restMod (b := ml_hol_kernelProg_env_18) ?_ rfl
  refine restLocal (b := ml_hol_kernel_funsProg_env_20) (c := ml_hol_kernelProg_env_17)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restVal (w := init_type_constants_v) ml_hol_kernel_funsProg_env_5 (pureCast
      (pureCon2 rfl (purePair (pureLit _) (pureLit _)) (pureCon2 rfl (purePair (pureLit _) (pureLit _))
        (pureCon0 rfl))) ?_) rfl ?_
    · rfl
    refine restRef (w := init_type_constants_v) ml_hol_kernel_funsProg_env_6 2 rfl rfl rfl ?_
    refine restVal (w := init_term_constants_v) ml_hol_kernel_funsProg_env_7 (pureCast
      (pureCon2 rfl (purePair (pureLit _) (pureCon2 rfl (pureLit _) (pureCon2 rfl (pureCon1 rfl (pureLit _))
        (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureCon2 rfl (pureCon1 rfl (pureLit _))
          (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureCon0 rfl)) (pureCon0 rfl)))) (pureCon0 rfl)))))
        (pureCon0 rfl)) ?_) rfl ?_
    · simp [init_term_constants_v,init_term_constants,LIST_v,PAIR_v,STRING_v,TYPE_v,holKernel.aty,
        holSyntax.Fun,holSyntax.Bool]
    refine restRef (w := init_term_constants_v) ml_hol_kernel_funsProg_env_8 3 rfl rfl rfl ?_
    refine restVal (w := init_axioms_v) ml_hol_kernel_funsProg_env_9 (pureMat
      (pureCon2 rfl (pureCon2 rfl (pureCon0 rfl) (pureCon2 rfl (pureLit _) (pureCon1 rfl (pureLit _))))
        (pureCon0 rfl)) (by simp [EVERY,evaluateProps.no_ptr_eq]) rfl (pureVar rfl)) rfl ?_
    refine restRef (w := init_axioms_v) ml_hol_kernel_funsProg_env_10 4 rfl rfl rfl ?_
    refine restVal (w := init_context_v) ml_hol_kernel_funsProg_env_11 (pureCast
      (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureCon2 rfl (pureLit _) (pureCon2 rfl (pureCon1 rfl (pureLit _))
        (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureCon2 rfl (pureCon1 rfl (pureLit _))
          (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureCon0 rfl)) (pureCon0 rfl)))) (pureCon0 rfl)))))
        (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureLit _)) (pureCon2 rfl (pureCon2 rfl (pureLit _) (pureLit _))
          (pureCon0 rfl)))) ?_) rfl ?_
    · simp [init_context_v,LIST_v,STRING_v,NUM_v,TYPE_v,holKernel.aty,holSyntax.Fun,holSyntax.Bool]
    refine restRef (w := init_context_v) ml_hol_kernel_funsProg_env_12 5 rfl rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_13 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_14 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_15 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_16 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_17 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_18 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_19 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_20 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_21 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_22 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_23 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_25) (c := ml_hol_kernelProg_env_16)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_24 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_25 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_26 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_29) (c := ml_hol_kernelProg_env_15)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_27 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_28 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_29 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_30 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_31 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_32 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_33 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_34 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_41) (c := ml_hol_kernelProg_env_14)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_35 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_36 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_37 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_38 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_39 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_40 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_41 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_42 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_43 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_44 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_45 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_46 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_47 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_48 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_49) (c := ml_hol_kernelProg_env_13)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restFun ml_hol_kernel_funsProg_env_49 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_50 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_51 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_52 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_64) (c := ml_hol_kernelProg_env_12)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_53 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_54 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_55 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_56 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_57 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_58 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_59 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_60 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_61 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_62 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_63 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_64 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_65 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_66 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_67 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_68 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_69 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_70 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_71 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_72 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_73 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_74 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_75 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_76 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_83) (c := ml_hol_kernelProg_env_11)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restVal (w := bool_ty_v) ml_hol_kernel_funsProg_env_77
      (pureCast (pureCon2 rfl (pureLit _) (pureCon0 rfl)) ?_) rfl ?_
    · simp [bool_ty_v,holKernel.bool_ty,TYPE_v,LIST_v,STRING_v]
    refine restFun ml_hol_kernel_funsProg_env_78 rfl rfl ?_
    refine restVal (w := aty_v) ml_hol_kernel_funsProg_env_79 (pureCast (pureCon1 rfl (pureLit _)) ?_) rfl ?_
    · simp [aty_v,holKernel.aty,TYPE_v,STRING_v]
    refine restVal (w := bty_v) ml_hol_kernel_funsProg_env_80 (pureCast (pureCon1 rfl (pureLit _)) ?_) rfl ?_
    · simp [bty_v,holKernel.bty,TYPE_v,STRING_v]
    refine restRec ml_hol_kernel_funsProg_env_81 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_82 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_83 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_84 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_85 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_86 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_87 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_90) (c := ml_hol_kernelProg_env_10)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_88 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_89 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_90 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_91 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_93) (c := ml_hol_kernelProg_env_9)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restFun ml_hol_kernel_funsProg_env_92 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_93 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_94 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_95 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_96 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_97 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_98 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_99) (c := ml_hol_kernelProg_env_8)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_99 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_100 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_103) (c := ml_hol_kernelProg_env_7)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restFun ml_hol_kernel_funsProg_env_101 rfl rfl ?_
    refine restFun ml_hol_kernel_funsProg_env_102 rfl rfl ?_
    refine restRec ml_hol_kernel_funsProg_env_103 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_104 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_105 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_106 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_107 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_108 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_109 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_110 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_111 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_112 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_113 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_114 rfl rfl ?_
  refine restLocal (b := ml_hol_kernel_funsProg_env_115) (c := ml_hol_kernelProg_env_6)
    (t := candle_init_state (ffi,po)) ?_ ?_ rfl
  · refine restRec ml_hol_kernel_funsProg_env_115 rfl rfl ?_
    exact restNil
  refine restFun ml_hol_kernel_funsProg_env_116 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_117 rfl rfl ?_
  refine restFun ml_hol_kernel_funsProg_env_118 rfl rfl ?_
  refine restFun ml_hol_kernelProg_env rfl rfl ?_
  refine restFun ml_hol_kernelProg_env_0 rfl rfl ?_
  refine restFun ml_hol_kernelProg_env_1 rfl rfl ?_
  refine restFun ml_hol_kernelProg_env_2 rfl rfl ?_
  refine restFun ml_hol_kernelProg_env_3 rfl rfl ?_
  refine restFun ml_hol_kernelProg_env_4 rfl rfl ?_
  refine restFun ml_hol_kernelProg_env_5 rfl rfl ?_
  refine restFun ml_hol_kernelProg_env_6 rfl rfl ?_
  exact restNil

/- HOL4: ⊢ EqualityType TYPE_TYPE -/
end ml_hol_kernelProg

namespace Aux.M24PartD
open HOL mlstring ast semanticPrimitives ml_translator ml_hol_kernel_funsProg

def codeGood {α : Type} (f : α → v) (x : α) :=
  no_closures (f x) ∧ ∀ y, (f x = f y ↔ x = y) ∧ types_match (f x) (f y)

theorem strGood (x : mlstring) : codeGood STRING_v x := by
  have h := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.2.2.2.2.1
  exact ⟨h.1 _ _ rfl,fun y => ⟨h.2.1 _ _ _ _ ⟨rfl,rfl⟩,h.2.2 _ _ _ _ ⟨rfl,rfl⟩⟩⟩

theorem listGood {α : Type} (f : α → v) (l : List α) (h : ∀ x ∈ l, codeGood f x) :
    codeGood (LIST_v f) l := by
  induction l with
  | nil =>
    constructor
    · simp [LIST_v,no_closures]
    · intro y; cases y <;> simp [LIST_v,types_match,types_match_list,ctor_same_type,same_type]
  | cons x xs ih =>
    have a := h x (List.mem_cons_self ..)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    constructor
    · simp [LIST_v,no_closures,a.1,b.1]
    · intro y
      cases y with
      | nil => simp [LIST_v,types_match,ctor_same_type,same_type]
      | cons z zs =>
        have c := a.2 z
        have d := b.2 zs
        simp [LIST_v,types_match,types_match_list,ctor_same_type,same_type,c.1,c.2,d.1,d.2]

theorem listMapCode {α : Type} (f : α → v) (l : List α) :
    LIST_v id (l.map f) = LIST_v f l := by
  induction l <;> simp_all [LIST_v]

theorem tyGood (x : holSyntax.type) : codeGood TYPE_v x := by
  induction x using holSyntax.type_ok.induct with
  | case1 n =>
    have h := strGood n
    constructor
    · simp [TYPE_v,no_closures,h.1]
    · intro y
      cases y with
      | Tyvar m =>
        have k := h.2 m
        simp [TYPE_v,types_match,types_match_list,ctor_same_type,same_type,k.1,k.2]
      | Tyapp m ts => simp [TYPE_v,types_match,ctor_same_type,same_type]
  | case2 n ts ih =>
    have h := strGood n
    have g := listGood TYPE_v ts ih
    constructor
    · simp [TYPE_v,listMapCode,no_closures,h.1,g.1]
    · intro y
      cases y with
      | Tyvar m => simp [TYPE_v,types_match,ctor_same_type,same_type]
      | Tyapp m us =>
        have k := h.2 m
        have j := g.2 us
        simp [TYPE_v,listMapCode,types_match,types_match_list,ctor_same_type,same_type,k.1,k.2,j.1,j.2]

theorem termGood : ∀ x, EqualityType_at TERM_TYPE x := by
  intro x
  induction x with
  | Var n t | Const n t =>
    have a := strGood n
    have b := tyGood t
    refine ⟨?_,?_,?_⟩
    · rintro u ⟨v,w,rfl,rfl,rfl⟩; simp [no_closures,a.1,b.1]
    · rintro u y z ⟨⟨v,w,rfl,rfl,rfl⟩,h⟩
      cases y <;> simp only [TERM_TYPE] at h <;> obtain ⟨r,s,rfl,h,k⟩ := h <;>
        simp_all [STRING_TYPE,TYPE_TYPE] <;>
        simp [a.2,b.2]
    · rintro u y z ⟨⟨v,w,rfl,rfl,rfl⟩,h⟩
      cases y <;> simp only [TERM_TYPE] at h <;> obtain ⟨r,s,rfl,h,k⟩ := h <;>
        try { simp_all [STRING_TYPE,TYPE_TYPE,types_match,types_match_list,ctor_same_type,same_type,a.2,b.2] }
  | Comb s t ihs iht | Abs s t ihs iht =>
    refine ⟨?_,?_,?_⟩
    · rintro u ⟨v,w,rfl,h,k⟩; simp [no_closures,ihs.1 _ h,iht.1 _ k]
    · rintro u y z ⟨⟨v,w,rfl,h,k⟩,g⟩
      cases y <;> simp only [TERM_TYPE] at g <;> obtain ⟨r,s,rfl,a,b⟩ := g <;>
        first
        | simp [ihs.2.1 _ _ _ ⟨h,a⟩,iht.2.1 _ _ _ ⟨k,b⟩]
        | simp
    · rintro u y z ⟨⟨v,w,rfl,h,k⟩,g⟩
      cases y <;> simp only [TERM_TYPE] at g <;> obtain ⟨r,s,rfl,a,b⟩ := g <;>
        first
        | simp [types_match,types_match_list,ctor_same_type,same_type,ihs.2.2 _ _ _ ⟨h,a⟩,iht.2.2 _ _ _ ⟨k,b⟩]
        | simp [types_match,types_match_list,ctor_same_type,same_type]

end Aux.M24PartD

namespace ml_hol_kernelProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ml_monad_translatorBase set_sep
open basisProg (basisProg_env_9)
open TextIOProg (raw_stdin_po)
open ml_hol_kernel_funsProg
open Aux.M24PartD

theorem EqualityType_TYPE_TYPE : EqualityType TYPE_TYPE := by
  refine ⟨?_,?_,?_⟩
  · rintro x u rfl
    exact (tyGood x).1
  · rintro x u y w ⟨rfl,rfl⟩
    exact ((tyGood x).2 y).1
  · rintro x u y w ⟨rfl,rfl⟩
    exact ((tyGood x).2 y).2

/- HOL4: ⊢ EqualityType TERM_TYPE -/
theorem EqualityType_TERM_TYPE : EqualityType TERM_TYPE := by
  exact (EqualityType_eq_at TERM_TYPE).mpr termGood

/- HOL4: ⊢ EqualityType THM_TYPE -/
theorem EqualityType_THM_TYPE : EqualityType THM_TYPE := by
  constructor
  · rintro ⟨l,t⟩ u ⟨a,b,rfl,h,k⟩
    have e := cfLetAuto.EqualityType_LIST_TYPE _ EqualityType_TERM_TYPE
    simp [no_closures,e.1 _ _ h,EqualityType_TERM_TYPE.1 _ _ k]
  · constructor
    · rintro ⟨l,t⟩ u ⟨m,s⟩ w ⟨⟨a,b,rfl,h,k⟩,⟨c,d,rfl,i,j⟩⟩
      have e := cfLetAuto.EqualityType_LIST_TYPE _ EqualityType_TERM_TYPE
      simp [e.2.1 _ _ _ _ ⟨h,i⟩,EqualityType_TERM_TYPE.2.1 _ _ _ _ ⟨k,j⟩]
    · rintro ⟨l,t⟩ u ⟨m,s⟩ w ⟨⟨a,b,rfl,h,k⟩,⟨c,d,rfl,i,j⟩⟩
      have e := cfLetAuto.EqualityType_LIST_TYPE _ EqualityType_TERM_TYPE
      simp [types_match,types_match_list,ctor_same_type,same_type,e.2.2 _ _ _ _ ⟨h,i⟩,EqualityType_TERM_TYPE.2.2 _ _ _ _ ⟨k,j⟩]

/- HOL4: ⊢ EqualityType UPDATE_TYPE -/
theorem EqualityType_UPDATE_TYPE : EqualityType UPDATE_TYPE := by
  have en := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).1
  have es := (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.2.2.2.2.1
  have et := EqualityType_TERM_TYPE
  have ey := EqualityType_TYPE_TYPE
  have el := cfLetAuto.EqualityType_LIST_TYPE _ (cfLetAuto.EqualityType_PAIR_TYPE _ _ es et)
  refine ⟨?_,?_,?_⟩
  · intro x u h
    cases x
    · obtain ⟨_,_,rfl,h0,h1⟩ := h
      simp [no_closures,el.1 _ _ h0,et.1 _ _ h1]
    · obtain ⟨_,_,_,_,rfl,h0,h1,h2,h3⟩ := h
      simp [no_closures,es.1 _ _ h0,et.1 _ _ h1,es.1 _ _ h2,es.1 _ _ h3]
    · obtain ⟨_,_,rfl,h0,h1⟩ := h
      simp [no_closures,es.1 _ _ h0,en.1 _ _ h1]
    · obtain ⟨_,_,rfl,h0,h1⟩ := h
      simp [no_closures,es.1 _ _ h0,ey.1 _ _ h1]
    · obtain ⟨_,rfl,h0⟩ := h
      simp [no_closures,et.1 _ _ h0]
  all_goals
    rintro x u y w ⟨h,k⟩
    cases x <;> cases y <;> simp only [UPDATE_TYPE] at h k <;>
      (first | obtain ⟨_,rfl,h0⟩ := h | obtain ⟨_,_,rfl,h0,h1⟩ := h | obtain ⟨_,_,_,_,rfl,h0,h1,h2,h3⟩ := h) <;>
      (first | obtain ⟨_,rfl,k0⟩ := k | obtain ⟨_,_,rfl,k0,k1⟩ := k | obtain ⟨_,_,_,_,rfl,k0,k1,k2,k3⟩ := k) <;>
      simp [types_match,types_match_list,ctor_same_type,same_type]
    · simp [el.2.1 _ _ _ _ ⟨h0,k0⟩,el.2.2 _ _ _ _ ⟨h0,k0⟩,et.2.1 _ _ _ _ ⟨h1,k1⟩,et.2.2 _ _ _ _ ⟨h1,k1⟩]
    · simp [es.2.1 _ _ _ _ ⟨h0,k0⟩,es.2.2 _ _ _ _ ⟨h0,k0⟩,et.2.1 _ _ _ _ ⟨h1,k1⟩,et.2.2 _ _ _ _ ⟨h1,k1⟩,es.2.1 _ _ _ _ ⟨h2,k2⟩,es.2.2 _ _ _ _ ⟨h2,k2⟩,es.2.1 _ _ _ _ ⟨h3,k3⟩,es.2.2 _ _ _ _ ⟨h3,k3⟩]
    · simp [es.2.1 _ _ _ _ ⟨h0,k0⟩,es.2.2 _ _ _ _ ⟨h0,k0⟩,en.2.1 _ _ _ _ ⟨h1,k1⟩,en.2.2 _ _ _ _ ⟨h1,k1⟩]
    · simp [es.2.1 _ _ _ _ ⟨h0,k0⟩,es.2.2 _ _ _ _ ⟨h0,k0⟩,ey.2.1 _ _ _ _ ⟨h1,k1⟩,ey.2.2 _ _ _ _ ⟨h1,k1⟩]
    · simp [et.2.1 _ _ _ _ ⟨h0,k0⟩,et.2.2 _ _ _ _ ⟨h0,k0⟩]

/- HOL4: ArrowP F (HOL_STORE,p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE) SYM sym_v -/
theorem sym_v_thm {φ : Type} (p : cfHeapsBase.ffi_proj φ) :
    ml_monad_translator.ArrowP False (HOL_STORE,p) (ml_monad_translator.PURE THM_TYPE)
      (ml_monad_translator.MONAD THM_TYPE HOL_EXN_TYPE) holKernel.SYM sym_v := by
  open Aux.M7PartE Aux.MCUPartD in
  set_option maxRecDepth 8000 in
  unfold sym_v
  refine clM fun st w x hx => ?_
  obtain ⟨h,c⟩ := x
  obtain ⟨uh,uc,rfl,hh,hc⟩ := hx
  refine matMV rfl rfl ?_
  refine matEqM (varE rfl hc) rfl rfl ?_ ?_
  · rintro t l r ut ul ur rfl ht hl hr
    refine congrM (retM (conSequent rfl (varE rfl hh)
      (conComb rfl (conComb rfl (conConst rfl (strE _) (varE rfl ht)) (varE rfl hr)) (varE rfl hl)))) ?_
    exact (if_pos rfl).symm
  · intro u hn
    exact congrM (failM _ rfl) (symMiss hn).symm

/- HOL4: ArrowP F (HOL_STORE,p) (PURE THM_TYPE) (ArrowM F (HOL_STORE,p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) PROVE_HYP
  prove_hyp_v -/
theorem prove_hyp_v_thm {φ : Type} (p : cfHeapsBase.ffi_proj φ) :
    ml_monad_translator.ArrowP False (HOL_STORE,p) (ml_monad_translator.PURE THM_TYPE)
      (ml_monad_translator.ArrowM False (HOL_STORE,p) (ml_monad_translator.PURE THM_TYPE)
        (ml_monad_translator.MONAD THM_TYPE HOL_EXN_TYPE)) holKernel.PROVE_HYP prove_hyp_v := by
  open Aux.M7PartE Aux.MCUPartD in
  set_option maxRecDepth 8000 in
  unfold prove_hyp_v
  refine clM fun st w x hx => funM fun st2 w2 y hy => ?_
  obtain ⟨h,c⟩ := x
  obtain ⟨k,d⟩ := y
  obtain ⟨uh,uc,rfl,hh,hc⟩ := hx
  obtain ⟨uk,ud,rfl,hk,hd⟩ := hy
  refine matMV rfl rfl ?_
  refine matMV rfl rfl ?_
  exact retM (conSequent rfl (apE (apE (varE rfl (arr2 term_union_v_thm)) (varE rfl hk))
    (apE (apE (varE rfl (arr2 term_remove_v_thm)) (varE rfl hd)) (varE rfl hh))) (varE rfl hc))

/- HOL4: (TYPE_TYPE --> TYPE_TYPE --> TYPE_TYPE) mk_fun_ty mk_fun_ty_1_v -/
end ml_hol_kernelProg

namespace Aux.M24PartD
open HOL mlstring ast «namespace» semanticPrimitives ml_prog ml_hol_kernel_funsProg
open ml_translator hiding Eq And



theorem mkTyEval {env : sem_env v} (a b : holSyntax.type)
    (ha : nsLookup env.v (Short (mlit "v1")) = some (TYPE_v a))
    (hb : nsLookup env.v (Short (mlit "v2")) = some (TYPE_v b))
    (ht : lookup_cons (Short (mlit "Tyapp")) env = some (2,TypeStamp (mlit "Tyapp") 41 1))
    (hn : lookup_cons (Short (mlit "[]")) env = some (0,TypeStamp (mlit "[]") 1 0))
    (hc : lookup_cons (Short (mlit "::")) env = some (2,TypeStamp (mlit "::") 1 1)) :
    Eval env (Con (some (Short (mlit "Tyapp")))
      [Lit (StrLit (mlit "fun")), Con (some (Short (mlit "::")))
        [ast.Ident (Short (mlit "v1")), Con (some (Short (mlit "::")))
          [ast.Ident (Short (mlit "v2")), Con (some (Short (mlit "[]"))) []]]])
      (TYPE_TYPE (holKernel.mk_fun_ty a b)) := by
  let args := Con (some (Short (mlit "::"))) [ast.Ident (Short (mlit "v1")),
    Con (some (Short (mlit "::"))) [ast.Ident (Short (mlit "v2")), Con (some (Short (mlit "[]"))) []]]
  have hl : Eval env args (LIST_TYPE TYPE_TYPE [a,b]) :=
    Aux.M5PartA.listCons hc (Eval_Var_Short (TYPE_TYPE a) _ rfl _ _ ha)
      (Aux.M5PartA.listCons hc (Eval_Var_Short (TYPE_TYPE b) _ rfl _ _ hb) (Aux.M5PartA.listNil _ hn))
  refine Eval_Con env _ _ [(STRING_TYPE (mlit "fun"),Lit (StrLit (mlit "fun"))),
    (LIST_TYPE TYPE_TYPE [a,b],args)] _ ⟨ht,⟨Eval_Val_STRING _ _,hl,trivial⟩,?_⟩
  intro vs h
  match vs with
  | [x,y] =>
    obtain ⟨hx,hy,_⟩ := h
    change STRING_TYPE (mlit "fun") x at hx
    change LIST_TYPE TYPE_TYPE [a,b] y at hy
    obtain ⟨u,v,rfl,hu,w,z,rfl,hw,hz⟩ := hy
    simp [STRING_TYPE,TYPE_TYPE,LIST_TYPE] at hx hu hw hz
    simp [hx,hu,hw,hz,TYPE_TYPE,holKernel.mk_fun_ty,TYPE_v,LIST_v]
  | [] | [_] | _::_::_::_ => simp [LIST_REL] at h

end Aux.M24PartD

namespace ml_hol_kernelProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ml_monad_translatorBase set_sep ml_hol_kernel_funsProg Aux.M24PartD
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem mk_fun_ty_1_v_thm :
    Arrow TYPE_TYPE (Arrow TYPE_TYPE TYPE_TYPE) holKernel.mk_fun_ty mk_fun_ty_1_v := by
  unfold mk_fun_ty_1_v
  apply (Eval_Fun_rw ..).mp
  apply Eval_Fun
  rintro _ a rfl
  apply Eval_Fun
  rintro _ b rfl
  apply mkTyEval
  all_goals (apply shortName; rfl)

/- HOL4: ArrowP F (HOL_STORE,p) (PURE (PAIR_TYPE TERM_TYPE TERM_TYPE)) (MONAD TERM_TYPE HOL_EXN_TYPE) mk_eq mk_eq_1_v -/
theorem mk_eq_1_v_thm {φ : Type} (p : cfHeapsBase.ffi_proj φ) :
    ml_monad_translator.ArrowP False (HOL_STORE,p)
      (ml_monad_translator.PURE (PAIR_TYPE TERM_TYPE TERM_TYPE))
      (ml_monad_translator.MONAD TERM_TYPE HOL_EXN_TYPE) holKernel.mk_eq mk_eq_1_v := by
  open Aux.M7PartE Aux.MCUPartD in
  refine inhabited fun _ => ?_
  unfold mk_eq_1_v
  refine clM fun st w x hx => ?_
  obtain ⟨l,r⟩ := x
  obtain ⟨ul,ur,rfl,hl,hr⟩ := hx
  refine matMV rfl rfl ?_
  refine congrM ?_ (mkEqTry (l,r))
  refine appM (a := STRING_TYPE) (appM (a := PAIR_TYPE TERM_TYPE TERM_TYPE)
    (appM (varM rfl (try_v_thm TERM_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE) p)) (funP ?_))
    (pairE (varE rfl hl) (varE rfl hr))) (strE _)
  intro st w x hx
  obtain ⟨a,b⟩ := x
  obtain ⟨ua,ub,rfl,ha,hb⟩ := hx
  refine matMV rfl rfl ?_
  unfold mkEqBody
  refine bindM (apM rfl (type_of_v_thm p) (varE rfl ha)) fun ty wt ht => ?_
  refine bindM (apM rfl (mk_const_v_thm p) (pairE (strE _) (nilE rfl))) fun e we he => ?_
  refine bindM (appM (apM rfl (inst_v_thm p)
    (consE rfl (pairE (varE rfl ht) (varE rfl aty_v_thm)) (nilE rfl))) (varE rfl he)) fun e' wi hi => ?_
  refine bindM (apM rfl (mk_comb_v_thm p) (pairE (varE rfl hi) (varE rfl ha))) fun a' wa ha' => ?_
  refine bindM (apM rfl (mk_comb_v_thm p) (pairE (varE rfl ha') (varE rfl hb))) fun z wz hz => ?_
  exact retM (varE rfl hz)

/- HOL4: (TERM_TYPE --> BOOL) is_eq is_eq_1_v -/
end ml_hol_kernelProg

namespace Aux.M24PartD
open HOL mlstring ast «namespace» semanticPrimitives ml_prog ml_hol_kernel_funsProg evaluate
open ml_translator hiding Eq And



end Aux.M24PartD

namespace ml_hol_kernelProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ml_monad_translatorBase set_sep ml_hol_kernel_funsProg Aux.M24PartD
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem is_eq_1_v_thm : Arrow TERM_TYPE BOOL holKernel.is_eq is_eq_1_v := by
  open Aux.M7PartE in
  unfold is_eq_1_v
  refine clA fun x u hu => ?_
  refine matEqE (varE rfl hu) rfl rfl (fun bs h => ?_) (fun bs h => ?_)
  · exact congrE trueE (propext (by simp [isEqIff,h]))
  · exact congrE falseE (propext (by simp [isEqIff,h]))

/- HOL4: ArrowP F (HOL_STORE,p) (PURE UNIT_TYPE) (MONAD (LIST_TYPE UPDATE_TYPE) HOL_EXN_TYPE) context context_v -/
theorem context_v_thm {φ : Type} (p : cfHeapsBase.ffi_proj φ) :
    ml_monad_translator.ArrowP False (HOL_STORE,p) (ml_monad_translator.PURE UNIT_TYPE)
      (ml_monad_translator.MONAD (LIST_TYPE UPDATE_TYPE) HOL_EXN_TYPE) holKernel.context context_v := by
  have contextRead (env : sem_env v)
      (look : ∀ w, nsLookup (write (mlit "v1") w env).v (Short (mlit "the_context")) = some the_context) :
      ml_monad_translator.ArrowP False (HOL_STORE,p) (ml_monad_translator.PURE UNIT_TYPE)
        (ml_monad_translator.MONAD (LIST_TYPE UPDATE_TYPE) HOL_EXN_TYPE) holKernel.context
        (Closure env (mlit "v1") (App Opderef [ast.Ident (Short (mlit "the_context"))])) := by
    rintro x t s _ _ ⟨⟨w,rfl,rfl,hw⟩,hs⟩
    letI : Nonempty φ := ⟨s.ffi.ffi_state⟩
    refine ⟨w,write (mlit "v1") w env,_,rfl,rfl,rfl,?_⟩
    intro junk
    have get := get_the_context_thm _ False t p (look w)
    obtain ⟨s',r',t',k,he,hv,hf⟩ := get _ (REFS_PRED_append junk _ _ _ hs)
    exact ⟨t',s',r',k,he,hv,REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩
  apply contextRead
  intro w
  (apply shortName; rfl)

/- HOL4: ArrowP F (HOL_STORE,p) (PURE THM_TYPE)
  (ArrowM F (HOL_STORE,p) (PURE (PAIR_TYPE (LIST_TYPE TERM_TYPE) TERM_TYPE)) (MONAD THM_TYPE HOL_EXN_TYPE)) ALPHA_THM
  alpha_thm_v -/
theorem alpha_thm_v_thm {φ : Type} (p : cfHeapsBase.ffi_proj φ) :
    ml_monad_translator.ArrowP False (HOL_STORE,p) (ml_monad_translator.PURE THM_TYPE)
      (ml_monad_translator.ArrowM False (HOL_STORE,p)
        (ml_monad_translator.PURE (PAIR_TYPE (LIST_TYPE TERM_TYPE) TERM_TYPE))
        (ml_monad_translator.MONAD THM_TYPE HOL_EXN_TYPE)) holKernel.ALPHA_THM alpha_thm_v := by
  open Aux.M7PartE Aux.MCUPartD in
  refine inhabited fun _ => ?_
  have ac : Arrow TERM_TYPE (Arrow TERM_TYPE BOOL) holKernel.aconv aconv_1_v := by
    unfold aconv_1_v
    refine clA fun x u hx => funA fun y w hy => ?_
    exact apE (apE (apE (varE rfl (arr3 raconv_v_thm)) (nilE rfl)) (varE rfl hx)) (varE rfl hy)
  unfold alpha_thm_v
  refine clM fun st w x hx => funM fun st2 w2 y hy => ?_
  obtain ⟨h,c⟩ := x
  obtain ⟨xs,q⟩ := y
  obtain ⟨uh,uc,rfl,hh,hc⟩ := hx
  obtain ⟨us,uq,rfl,hs,hq⟩ := hy
  refine matMV rfl rfl ?_
  refine matMV rfl rfl ?_
  refine ifM (apE (apE (varE rfl (arr2 ac)) (varE rfl hc)) (varE rfl hq)) (fun h1 => ?_) (fun h1 => ?_)
  · refine pureLet (apE (apE (varE rfl (arr2 list_to_hypset_1_v_thm)) (varE rfl hs)) (nilE rfl)) fun wk hk => ?_
    refine ifM (apE (apE (varE rfl (arr2 (Aux.MCUPartC.c_ListProg_every_v TERM_TYPE)))
      (funA (f := fun x => EXISTS (holKernel.aconv x) (holKernel.list_to_hypset xs [])) fun x u hx =>
        apE (apE (varE rfl (arr2 (Aux.MCUPartC.c_ListProg_exists_v TERM_TYPE)))
          (apE (varE rfl (arr1 ac)) (varE rfl hx))) (varE rfl hk))) (varE rfl hh))
      (fun h2 => ?_) (fun h2 => ?_)
    · refine congrM ?_ ((alphaEq h c xs q).trans (if_pos ⟨h1,h2⟩)).symm
      refine bindM (appM (appM (varM rfl (map_1_v_thm TYPE_TYPE TERM_TYPE p)) (varE rfl (type_of_v_thm p)))
        (varE rfl hk)) fun ts wt ht => ?_
      refine ifM (apE (apE (varE rfl (arr2 (Aux.MCUPartC.c_ListProg_every_v TYPE_TYPE)))
        (funA (f := fun t => t = holKernel.bool_ty) fun t u hu =>
          Eval_Equality _ _ _ TYPE_TYPE _ _ ⟨varE rfl hu,varE rfl bool_ty_v_thm⟩ EqualityType_TYPE_TYPE))
          (varE rfl ht)) (fun h3 => ?_) (fun h3 => ?_)
      · exact congrM (retM (conSequent rfl (varE rfl hk) (varE rfl hq))) (if_pos h3).symm
      · exact congrM (failM _ rfl) (if_neg h3).symm
    · exact congrM (failM _ rfl) ((alphaEq h c xs q).trans (if_neg fun k => h2 k.2)).symm
  · exact congrM (failM _ rfl) ((alphaEq h c xs q).trans (if_neg fun k => h1 k.1)).symm

/- HOL4: (TERM_TYPE --> TERM_TYPE --> BOOL) aconv aconv_1_v -/
theorem aconv_1_v_thm :
    Arrow TERM_TYPE (Arrow TERM_TYPE BOOL) holKernel.aconv aconv_1_v := by
  unfold aconv_1_v
  apply (Eval_Fun_rw ..).mp
  apply Eval_Fun
  intro u x hx
  apply Eval_Fun
  intro w y hy
  refine Eval_Arrow TERM_TYPE BOOL (holKernel.raconv [] x) _ _ _ y ?_ (Eval_Var_Short _ _ hy _ _ ?_)
  · refine Eval_Arrow TERM_TYPE (Arrow TERM_TYPE BOOL) (holKernel.raconv []) _ _ _ x ?_ (Eval_Var_Short _ _ hx _ _ ?_)
    · refine Eval_Arrow (LIST_TYPE (PAIR_TYPE TERM_TYPE TERM_TYPE)) _ holKernel.raconv _ _ _ [] ?_ ?_
      · apply Eval_Var_Short _ _ raconv_v_thm
        (apply shortName; rfl)
      · apply Aux.M5PartA.listNil
        (apply shortName; rfl)
    · (apply shortName; rfl)
  · (apply shortName; rfl)

end ml_hol_kernelProg
