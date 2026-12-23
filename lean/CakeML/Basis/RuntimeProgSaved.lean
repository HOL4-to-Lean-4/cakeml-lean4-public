import CakeML.Basis.RuntimeProg
import CakeML.Aux.MCUPartB.Rules

open Classical
noncomputable section

namespace RuntimeProg

open HOL semanticPrimitives
open ml_translator hiding Eq And

/- HOL4: ⊢ (UNIT_TYPE --> UNIT_TYPE) fullGC fullgc_v -/
theorem fullgc_v_thm :
    Arrow UNIT_TYPE UNIT_TYPE fullGC fullgc_v := by
  open Aux.M7PartE in
  exact clA fun x u hu => Eval_force_unit_type _ _ _ UNIT_TYPE _ x (varE rfl hu)
    (Eval_force_gc_to_run _ _ _ 0 0 (intE 0) (intE 0))

/- HOL4: ⊢ (UNIT_TYPE --> UNIT_TYPE) fail fail_v -/
theorem fail_v_thm :
    Arrow UNIT_TYPE UNIT_TYPE fail fail_v := by
  open Aux.M7PartE in
  exact clA fun x u hu => Eval_force_unit_type _ _ _ UNIT_TYPE _ x (varE rfl hu)
    (Eval_force_out_of_memory_error _ _ UNIT_TYPE x (varE rfl hu))

/- HOL4: ⊢ (STRING_TYPE --> UNIT_TYPE) debugMsg debugmsg_v -/
theorem debugmsg_v_thm :
    Arrow STRING_TYPE UNIT_TYPE debugMsg debugmsg_v := by
  open Aux.M7PartE in
  exact clA fun x u hu => Eval_empty_ffi _ _ x (varE rfl hu)

end RuntimeProg
