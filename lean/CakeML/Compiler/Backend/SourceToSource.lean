import CakeML.Compiler.Backend.SourceDce
import CakeML.Compiler.Backend.SourceLet
import CakeML.Compiler.Backend.SourceLiftConsts

noncomputable section
open Classical
namespace source_to_source

/- HOL4: Definition compile_def:
  compile p =
    let p = source_dce$compile_decs p in
    let p = source_let$compile_decs p in
    let p = source_lift_consts$compile_decs p in
      p
End -/
def compile (p : List ast.dec) :=
  source_lift_consts.compile_decs (source_let.compile_decs (source_dce.compile_decs p))
/- HOL4: Definition inc_compile_def:
  inc_compile p =
    let p = source_let$compile_decs p in
    let p = source_lift_consts$compile_decs p in
      p
End -/
def inc_compile (p : List ast.dec) :=
  source_lift_consts.compile_decs (source_let.compile_decs p)

end source_to_source
