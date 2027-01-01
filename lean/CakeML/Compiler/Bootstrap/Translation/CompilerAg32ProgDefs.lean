import CakeML.Compiler.Bootstrap.Translation.CompilerCommonProgLast

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compiler_ag32Prog
open HOL
open ast (App Con Ident If Let Mat Opapp Pcon Pvar exp op pat)
open compiler_commonProg (compiler_commonProg_env_48)
open ml_prog (init_env merge_env)
open mlstring (implode mlstring)
open semanticPrimitives (Recclosure sem_env v)

/- HOL4: main_v =
  Recclosure (merge_env compiler_commonProg_env_48 init_env)
    [(«main»,«u»,
      Let (SOME « v0») (Con NONE [])
        (Let (SOME «cl») (App Opapp [Var (Long «CommandLine» (Short «arguments»)); Var (Short « v0»)])
           (Let (SOME « v1») (App Opapp [Var (Short «compiler_common_has_help_flag»); Var (Short «cl»)])
              (If (Var (Short « v1»)) (App Opapp [Var (Short «print»); Var (Short «compiler_help_string»)])
                 (Let (SOME « v2») (App Opapp [Var (Short «compiler_common_has_version_flag»); Var (Short «cl»)])
                    (If (Var (Short « v2»))
                       (App Opapp [Var (Short «print»); Var (Short «compiler_current_build_info_str»)])
                       (Let (SOME « v3») (Con NONE [])
                          (Let (SOME « v4») (App Opapp [Var (Long «TextIO» (Short «openStdIn»)); Var (Short « v3»)])
                             (Let (SOME « v5») (App Opapp [Var (Long «TextIO» (Short «inputAll»)); Var (Short « v4»)])
                                (Let (SOME « v6») (App Opapp [Var (Long «String» (Short «explode»)); Var (Short « v5»)])
                                   (Let (SOME « v7»)
                                      (App Opapp
                                         [App Opapp [Var (Short «compiler_compile_main»); Var (Short «cl»)];
                                          Var (Short « v6»)])
                                      (Mat (Var (Short « v7»))
                                         [(Pcon NONE [Pvar «c»; Pvar «e»],
                                           Let NONE (App Opapp [Var (Short «print_app_list»); Var (Short «c»)])
                                             (Let NONE
                                                (App Opapp
                                                   [App Opapp
                                                      [Var (Long «TextIO» (Short «output»));
                                                       Var (Long «TextIO» (Short «stdErr»))]; Var (Short «e»)])
                                                (App Opapp
                                                   [Var (Short «compiler_commonprog_nonzero_exit_code_for_error_msg»);
                                                    Var (Short «e»)])))]))))))))))))] «main» -/
def main_v : v :=
  Recclosure (merge_env compiler_commonProg_env_48 init_env)
    [(implode (lit "main"), implode (lit "u"),
        Let (some (implode (lit " v0"))) (Con none [])
          (Let (some (implode (lit "cl")))
            (App Opapp
              [Ident («namespace».Long (implode (lit "CommandLine")) («namespace».Short (implode (lit "arguments")))),
                Ident («namespace».Short (implode (lit " v0")))])
            (Let (some (implode (lit " v1")))
              (App Opapp
                [Ident («namespace».Short (implode (lit "compiler_common_has_help_flag"))),
                  Ident («namespace».Short (implode (lit "cl")))])
              (If (Ident («namespace».Short (implode (lit " v1"))))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "print"))),
                    Ident («namespace».Short (implode (lit "compiler_help_string")))])
                (Let (some (implode (lit " v2")))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "compiler_common_has_version_flag"))),
                      Ident («namespace».Short (implode (lit "cl")))])
                  (If (Ident («namespace».Short (implode (lit " v2"))))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "print"))),
                        Ident («namespace».Short (implode (lit "compiler_current_build_info_str")))])
                    (Let (some (implode (lit " v3"))) (Con none [])
                      (Let (some (implode (lit " v4")))
                        (App Opapp
                          [Ident
                              («namespace».Long (implode (lit "TextIO"))
                                («namespace».Short (implode (lit "openStdIn")))),
                            Ident («namespace».Short (implode (lit " v3")))])
                        (Let (some (implode (lit " v5")))
                          (App Opapp
                            [Ident
                                («namespace».Long (implode (lit "TextIO"))
                                  («namespace».Short (implode (lit "inputAll")))),
                              Ident («namespace».Short (implode (lit " v4")))])
                          (Let (some (implode (lit " v6")))
                            (App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "String"))
                                    («namespace».Short (implode (lit "explode")))),
                                Ident («namespace».Short (implode (lit " v5")))])
                            (Let (some (implode (lit " v7")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "compiler_compile_main"))),
                                      Ident («namespace».Short (implode (lit "cl")))],
                                  Ident («namespace».Short (implode (lit " v6")))])
                              (Mat (Ident («namespace».Short (implode (lit " v7"))))
                                [(Pcon none [Pvar (implode (lit "c")), Pvar (implode (lit "e"))],
                                    Let none
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "print_app_list"))),
                                          Ident («namespace».Short (implode (lit "c")))])
                                      (Let none
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "TextIO"))
                                                    («namespace».Short (implode (lit "output")))),
                                                Ident
                                                  («namespace».Long (implode (lit "TextIO"))
                                                    («namespace».Short (implode (lit "stdErr"))))],
                                            Ident («namespace».Short (implode (lit "e")))])
                                        (App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "compiler_commonprog_nonzero_exit_code_for_error_msg"))),
                                            Ident («namespace».Short (implode (lit "e")))])))]))))))))))))]
    (implode (lit "main"))

end compiler_ag32Prog
