import CakeML.Compiler.Scheme.Compilation.SchemeCompilerCompileDefs
import CakeML.CvTranslator.Native.SchemeRun
import CakeML.CvTranslator.Native.CompileCake

noncomputable section
open Classical
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace scheme_compilerCompile
open HOL

theorem Aux.compiled_exists : ∃ x : List (Option (spt Nat)) × backend.config × List (mlstring.mlstring × Nat × Nat), Aux.compiled_spec x.1 x.2.1 x.2.2 := by
  obtain ⟨o, i, s, h⟩ := CvNative.compiled_of_run CvNative.compile_cake CvNative.cfgV_den CvNative.Scheme.progV_ok CvNative.Scheme.oracle_ok CvNative.Scheme.run
  rw [CvNative.Scheme.codeV_ok, CvNative.Scheme.dataV_ok, CvNative.Scheme.confV_ok] at h
  exact ⟨(o, i, s), h⟩

/- HOL4: compile x64_config (set_oracle x64_backend_config oracle) scheme_compiler_prog = SOME (code,data,info) ∧
  ffis = ffinames_to_string_list (the [] info.lab_conf.ffi_names) ∧ syms = info.symbols ∧ LENGTH code = 237634 ∧
  LENGTH data = 9945 ∧ info.lab_conf.shmem_extra = [] ∧ prog_syntax_ok scheme_compiler_prog ∧
  conf = encode_backend_config info -/
/-- The proof runs the compiler with `native_decide`, so it trusts Lean's compiler (axiom `Lean.trustCompiler`), as HOL4's proof trusts its evaluator `cv_compute`.
Its counterpart for the other front end does the same. `COMPILER_TRUST.tsv` lists all theorems that trust the compiler. -/
theorem scheme_compiler_compiled :
      backend.compile x64_target.x64_config (backend.set_oracle x64_config.x64_backend_config oracle) scheme_compilerProg.scheme_compiler_prog =
        some (code, data, info) ∧
      ffis = backend.ffinames_to_string_list (misc.the [] info.lab_conf.ffi_names) ∧ syms = info.symbols ∧
      LENGTH code = 237634 ∧ LENGTH data = 9945 ∧ info.lab_conf.shmem_extra = [] ∧ ml_prog.prog_syntax_ok scheme_compilerProg.scheme_compiler_prog ∧
      conf = backend_enc_dec.encode_backend_config info :=
  Aux.compiled.property (Aux.compiled_exists)

end scheme_compilerCompile
end
