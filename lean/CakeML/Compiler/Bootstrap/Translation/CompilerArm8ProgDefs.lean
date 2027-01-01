import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compiler_arm8Prog
open HOL
open ast (App Con Ident Let Opapp exp op)
open compiler_mainProg (compiler_mainProg_env_23)
open ml_prog (init_env merge_env write)
open mlstring (implode mlstring)
open semanticPrimitives (Recclosure sem_env v)

/- HOL4: main_v =
  Recclosure (merge_env compiler_mainProg_env_23 init_env)
    [(«main»,«u»,
      Let (SOME « v0») (Con (SOME (Short «Hostarm8»)) [])
        (Let (SOME « v1») (Con NONE [Var (Short « v0»); Var (Short «u»)])
           (App Opapp [Var (Short «main_host»); Var (Short « v1»)])))] «main» -/
def main_v : v :=
  Recclosure (merge_env compiler_mainProg_env_23 init_env)
    [(implode (lit "main"), implode (lit "u"),
        Let (some (implode (lit " v0"))) (Con (some («namespace».Short (implode (lit "Hostarm8")))) [])
          (Let (some (implode (lit " v1")))
            (Con none [Ident («namespace».Short (implode (lit " v0"))), Ident («namespace».Short (implode (lit "u")))])
            (App Opapp
              [Ident («namespace».Short (implode (lit "main_host"))),
                Ident («namespace».Short (implode (lit " v1")))])))]
    (implode (lit "main"))

/- HOL4: compiler_arm8Prog_env = write «main» main_v compiler_mainProg_env_23 -/
def compiler_arm8Prog_env : sem_env v := write (implode (lit "main")) main_v compiler_mainProg_env_23

end compiler_arm8Prog
