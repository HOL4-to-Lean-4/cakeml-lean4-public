import CakeML.Translator.MlTranslator
import CakeML.Basis.HashtableProg

noncomputable section
open Classical
namespace CommandLineProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open HashtableProg  CharProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}


/- HOL4: CommandLine_read16bit_v =
  Recclosure (merge_env empty_env (merge_env empty_env (merge_env HashtableProg_env_15 init_env)))
    [(«read16bit»,«a»,
      Let (SOME «w0») (App Opapp [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «a»)]; Lit (IntLit 0)])
        (Let (SOME «w1»)
           (App Opapp [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «a»)]; Lit (IntLit 1)])
           (Let (SOME « v1») (App Opapp [Var (Long «Word8» (Short «toInt»)); Var (Short «w1»)])
              (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «*»); Var (Short « v1»)]; Lit (IntLit 256)])
                 (Let (SOME « v0») (App Opapp [Var (Long «Word8» (Short «toInt»)); Var (Short «w0»)])
                    (App Opapp [App Opapp [Var (Short «+»); Var (Short « v0»)]; Var (Short « v2»)]))))))] «read16bit» -/
def CommandLine_read16bit_v : v :=
  Recclosure (merge_env empty_env (merge_env empty_env (merge_env HashtableProg_env_15 init_env))) [((mlit "read16bit"),(mlit "a"), ast.Let (some (mlit "w0")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "a"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "w1")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "a"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "toInt"))), ast.Var (Short (mlit "w1"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "*")), ast.Var (Short (mlit " v1"))], ast.Lit (ast.IntLit 256)]) (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "toInt"))), ast.Var (Short (mlit "w0"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v2"))]))))))] (mlit "read16bit")
/- HOL4: CommandLineProg_env = write «read16bit» CommandLine_read16bit_v empty_env -/
def CommandLineProg_env : sem_env v :=
  write (mlit "read16bit") CommandLine_read16bit_v empty_env
/- HOL4: CommandLine_write16bit_v =
  Recclosure (merge_env CommandLineProg_env (merge_env empty_env (merge_env HashtableProg_env_15 init_env)))
    [(«write16bit»,«a»,
      Fun «i»
        (Let (SOME « v0») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Var (Short «i»)])
           (Let NONE
              (App Opapp
                 [App Opapp [App Opapp [Var (Long «Word8Array» (Short «update»)); Var (Short «a»)]; Lit (IntLit 0)];
                  Var (Short « v0»)])
              (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «div»); Var (Short «i»)]; Lit (IntLit 256)])
                 (Let (SOME « v2») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Var (Short « v1»)])
                    (App Opapp
                       [App Opapp
                          [App Opapp [Var (Long «Word8Array» (Short «update»)); Var (Short «a»)]; Lit (IntLit 1)];
                        Var (Short « v2»)]))))))] «write16bit» -/
def CommandLine_write16bit_v : v :=
  Recclosure (merge_env CommandLineProg_env (merge_env empty_env (merge_env HashtableProg_env_15 init_env))) [((mlit "write16bit"),(mlit "a"), ast.Fun (mlit "i") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Var (Short (mlit "i"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "a"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "div")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 256)]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Var (Short (mlit " v1"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "a"))], ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit " v2"))]))))))] (mlit "write16bit")
/- HOL4: CommandLineProg_env_0 = write «write16bit» CommandLine_write16bit_v CommandLineProg_env -/
def CommandLineProg_env_0 : sem_env v :=
  write (mlit "write16bit") CommandLine_write16bit_v CommandLineProg_env
/- HOL4: CommandLine_cloop_v =
  Recclosure (merge_env CommandLineProg_env_0 (merge_env empty_env (merge_env HashtableProg_env_15 init_env)))
    [(«cloop»,«a»,
      Fun «n»
        (Fun «acc»
           (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Lit (IntLit 0)])
              (If (Var (Short « v0»)) (Var (Short «acc»))
                 (Let (SOME «n») (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Lit (IntLit 1)])
                    (Let (SOME «u») (App Opapp [App Opapp [Var (Short «write16bit»); Var (Short «a»)]; Var (Short «n»)])
                       (Let (SOME «u») (App (FFI «get_arg_length») [Lit (StrLit «»); Var (Short «a»)])
                          (Let (SOME «l») (App Opapp [Var (Short «read16bit»); Var (Short «a»)])
                             (Let (SOME « v2») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
                                (Let (SOME « v1»)
                                   (App Opapp [App Opapp [Var (Short «max»); Lit (IntLit 2)]; Var (Short «l»)])
                                   (Let (SOME «tmp»)
                                      (App Opapp
                                         [App Opapp [Var (Long «Word8Array» (Short «array»)); Var (Short « v1»)];
                                          Var (Short « v2»)])
                                      (Let (SOME «u»)
                                         (App Opapp
                                            [App Opapp [Var (Short «write16bit»); Var (Short «tmp»)]; Var (Short «n»)])
                                         (Let (SOME «u») (App (FFI «get_arg») [Lit (StrLit «»); Var (Short «tmp»)])
                                            (Let (SOME «arg»)
                                               (App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Long «Word8Array» (Short «substring»)); Var (Short «tmp»)];
                                                      Lit (IntLit 0)]; Var (Short «l»)])
                                               (Let (SOME « v3»)
                                                  (Con (SOME (Short «::»)) [Var (Short «arg»); Var (Short «acc»)])
                                                  (App Opapp
                                                     [App Opapp
                                                        [App Opapp [Var (Short «cloop»); Var (Short «a»)];
                                                         Var (Short «n»)]; Var (Short « v3»)]))))))))))))))))] «cloop» -/
def CommandLine_cloop_v : v :=
  Recclosure (merge_env CommandLineProg_env_0 (merge_env empty_env (merge_env HashtableProg_env_15 init_env))) [((mlit "cloop"),(mlit "a"), ast.Fun (mlit "n") (ast.Fun (mlit "acc") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Var (Short (mlit "acc"))) (ast.Let (some (mlit "n")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit "u")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "write16bit")), ast.Var (Short (mlit "a"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit "u")) (ast.App (FFI (mlit "get_arg_length")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "a"))]) (ast.Let (some (mlit "l")) (ast.App Opapp [ast.Var (Short (mlit "read16bit")), ast.Var (Short (mlit "a"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "max")), ast.Lit (ast.IntLit 2)], ast.Var (Short (mlit "l"))]) (ast.Let (some (mlit "tmp")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit "u")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "write16bit")), ast.Var (Short (mlit "tmp"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit "u")) (ast.App (FFI (mlit "get_arg")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "tmp"))]) (ast.Let (some (mlit "arg")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "tmp"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "l"))]) (ast.Let (some (mlit " v3")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "arg")), ast.Var (Short (mlit "acc"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "cloop")), ast.Var (Short (mlit "a"))], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit " v3"))]))))))))))))))))] (mlit "cloop")
/- HOL4: CommandLineProg_env_1 = write «cloop» CommandLine_cloop_v CommandLineProg_env_0 -/
def CommandLineProg_env_1 : sem_env v :=
  write (mlit "cloop") CommandLine_cloop_v CommandLineProg_env_0
/- HOL4: CommandLine_cline_v =
  Recclosure
    (merge_env empty_env
       (merge_env CommandLineProg_env_1 (merge_env empty_env (merge_env HashtableProg_env_15 init_env))))
    [(«cline»,«u»,
      Mat (Var (Short «u»))
        [(Pcon NONE [],
          Let (SOME « v0») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
            (Let (SOME «a»)
               (App Opapp [App Opapp [Var (Long «Word8Array» (Short «array»)); Lit (IntLit 2)]; Var (Short « v0»)])
               (Let (SOME «u») (App (FFI «get_arg_count») [Lit (StrLit «»); Var (Short «a»)])
                  (Let (SOME «n») (App Opapp [Var (Short «read16bit»); Var (Short «a»)])
                     (Let (SOME « v1») (Con (SOME (Short «[]»)) [])
                        (App Opapp
                           [App Opapp [App Opapp [Var (Short «cloop»); Var (Short «a»)]; Var (Short «n»)];
                            Var (Short « v1»)]))))))])] «cline» -/
def CommandLine_cline_v : v :=
  Recclosure (merge_env empty_env (merge_env CommandLineProg_env_1 (merge_env empty_env (merge_env HashtableProg_env_15 init_env)))) [((mlit "cline"),(mlit "u"), ast.Mat (ast.Var (Short (mlit "u"))) [(ast.Pcon none [], ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "a")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Lit (ast.IntLit 2)], ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit "u")) (ast.App (FFI (mlit "get_arg_count")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "a"))]) (ast.Let (some (mlit "n")) (ast.App Opapp [ast.Var (Short (mlit "read16bit")), ast.Var (Short (mlit "a"))]) (ast.Let (some (mlit " v1")) (ast.Con (some (Short (mlit "[]"))) []) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "cloop")), ast.Var (Short (mlit "a"))], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit " v1"))]))))))])] (mlit "cline")
/- HOL4: CommandLineProg_env_2 = write «cline» CommandLine_cline_v empty_env -/
def CommandLineProg_env_2 : sem_env v :=
  write (mlit "cline") CommandLine_cline_v empty_env
/- HOL4: CommandLine_name_v =
  Recclosure
    (merge_env CommandLineProg_env_2
       (merge_env CommandLineProg_env_1 (merge_env empty_env (merge_env HashtableProg_env_15 init_env))))
    [(«name»,«u»,
      Let (SOME « v0») (App Opapp [Var (Short «cline»); Var (Short «u»)])
        (App Opapp [Var (Long «List» (Short «hd»)); Var (Short « v0»)]))] «name» -/
def CommandLine_name_v : v :=
  Recclosure (merge_env CommandLineProg_env_2 (merge_env CommandLineProg_env_1 (merge_env empty_env (merge_env HashtableProg_env_15 init_env)))) [((mlit "name"),(mlit "u"), ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "cline")), ast.Var (Short (mlit "u"))]) (ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "hd"))), ast.Var (Short (mlit " v0"))]))] (mlit "name")
/- HOL4: CommandLineProg_env_3 = write «name» CommandLine_name_v CommandLineProg_env_2 -/
def CommandLineProg_env_3 : sem_env v :=
  write (mlit "name") CommandLine_name_v CommandLineProg_env_2
/- HOL4: CommandLine_arguments_v =
  Recclosure
    (merge_env CommandLineProg_env_3
       (merge_env CommandLineProg_env_1 (merge_env empty_env (merge_env HashtableProg_env_15 init_env))))
    [(«arguments»,«u»,
      Let (SOME « v0») (App Opapp [Var (Short «cline»); Var (Short «u»)])
        (App Opapp [Var (Long «List» (Short «tl»)); Var (Short « v0»)]))] «arguments» -/
def CommandLine_arguments_v : v :=
  Recclosure (merge_env CommandLineProg_env_3 (merge_env CommandLineProg_env_1 (merge_env empty_env (merge_env HashtableProg_env_15 init_env)))) [((mlit "arguments"),(mlit "u"), ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "cline")), ast.Var (Short (mlit "u"))]) (ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "tl"))), ast.Var (Short (mlit " v0"))]))] (mlit "arguments")
/- HOL4: CommandLineProg_env_4 = write «arguments» CommandLine_arguments_v CommandLineProg_env_3 -/
def CommandLineProg_env_4 : sem_env v :=
  write (mlit "arguments") CommandLine_arguments_v CommandLineProg_env_3
/- HOL4: CommandLineProg_env_5 = merge_env CommandLineProg_env_4 empty_env -/
def CommandLineProg_env_5 : sem_env v :=
  merge_env CommandLineProg_env_4 empty_env
/- HOL4: CommandLineProg_env_6 = write_mod «CommandLine» CommandLineProg_env_5 HashtableProg_env_15 -/
def CommandLineProg_env_6 : sem_env v :=
  write_mod (mlit "CommandLine") CommandLineProg_env_5 HashtableProg_env_15


end CommandLineProg
