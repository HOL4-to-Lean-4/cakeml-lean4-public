import CakeML.CvTranslator.Native.Run
import CakeML.CvTranslator.Native.Quote
set_option linter.unusedSimpArgs false

/-! The x64 backend configuration as a value for the evaluator. -/
namespace CvNative
open HOL basis_cv source_cv to_data_cv mlstring

/-- the source configuration after CakeML's primitive types -/
def srcConfig : source_to_flat.config :=
    { next := { vidx := 0, tidx := 2, eidx := 4 }
      mod_env :=
        { c := .Bind [(mlit "::", (0, some (1, [(0, 0), (0, 2)]))), (mlit "[]", (0, some (1, [(0, 0), (0, 2)]))),
              (mlit "True", (1, some (0, [(0, 0), (1, 0)]))), (mlit "False", (0, some (0, [(0, 0), (1, 0)]))),
              (mlit "Subscript", (3, none)), (mlit "Div", (2, none)), (mlit "Chr", (1, none)), (mlit "Bind", (0, none))] [],
          v := .Bind [] [] }
      pattern_cfg := { pat_heuristic := 0 }
      envs := { next := 0, env_gens := .LN } }

theorem prim_src_config_eq : backend.prim_src_config = srcConfig := by
  unfold srcConfig
  simp [backend.prim_src_config, primTypes.prim_types_program, source_to_flat.empty_config, source_to_flat.empty_env,
      source_to_flat.compile_decs, source_to_flat.extend_env, source_to_flat.alloc_tags, flat_pattern.init_config,
      REVERSE, LENGTH, «namespace».nsEmpty, «namespace».nsAppend, «namespace».nsBind, «namespace».nsSing,
      «namespace».alist_to_ns, MAPi, source_to_flat.alloc_tags1, «namespace».nsMap, sptree.insert, sptree.lookup, source_to_flat.lookup_inc]

theorem config_eq : x64_config.x64_backend_config = { x64_config.x64_backend_config with source_conf := srcConfig } := by
  rw [← prim_src_config_eq]; rfl

cv_quote cfgV := from_backend_backend_config { x64_config.x64_backend_config with source_conf := srcConfig }

theorem cfgV_den : cfgV.den = from_backend_backend_config x64_config.x64_backend_config := by rw [config_eq]; exact cfgV_ok

end CvNative
