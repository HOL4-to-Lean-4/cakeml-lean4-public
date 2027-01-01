import CakeML.Prelude.M25Library
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Proofs.SourceEvalOracleProof
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Compiler.Backend.Semantics.EvalSemProps
import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Compiler.Repl.ReplTypesDefs
import CakeML.Compiler.Repl.ReplCheckAndTweakDefs
import CakeML.Compiler.Repl.ReplInitDefs
import CakeML.Compiler.Repl.ReplInputRepresentationDefs
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Bootstrap.Translation.FromLabProg
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compiler_replProof
open HOL
open asm (asm_config)
open ast (ast_t dec exp locs lop op pat shape_assert)
open backend (compile_inc_progs_for_eval config)
open compiler_mainProg (compiler_fun_v)
open from_labProg (BACKEND_CONFIG_v)
open mlstring (mlstring)
open semanticPrimitives (Closure Conv do_opapp sem_env stamp v)
open source_eval_oracleProof (v_fun_abs)

/- HOL4: ∀c. compiler_inst c =
      (λ(x,y,z).
         do
           cfg <- v_fun_abs 𝕌(:backend$config) BACKEND_CONFIG_v y;
           (cfg2,bs,ws) <- compile_inc_progs_for_eval c (x,cfg,z);
           SOME (BACKEND_CONFIG_v cfg2,bs,ws)
         od) -/
def compiler_inst (c : asm_config) : (Nat × Nat) × v × List dec → Option (v × mlstring × List (word (Fin 64))) :=
  fun (x, (y, z)) =>
    OPTION_BIND (v_fun_abs UNIV BACKEND_CONFIG_v y) fun cfg =>
      OPTION_BIND (compile_inc_progs_for_eval c (x, cfg, z)) fun (cfg2, (bs, ws)) =>
        some (BACKEND_CONFIG_v cfg2, bs, ws)

/- HOL4: ∀host_v.
    compiler_fun_cl host_v =
    case do_opapp [compiler_fun_v; host_v] of
      NONE => Conv NONE []
    | SOME (env,Raise v38) => Conv NONE []
    | SOME (env,Handle v39 v40) => Conv NONE []
    | SOME (env,Lit v41) => Conv NONE []
    | SOME (env,Con v42 v43) => Conv NONE []
    | SOME (env,Var v44) => Conv NONE []
    | SOME (env,Fun x e) => Closure env x e
    | SOME (env,App v47 v48) => Conv NONE []
    | SOME (env,Log v49 v50 v51) => Conv NONE []
    | SOME (env,If v52 v53 v54) => Conv NONE []
    | SOME (env,Mat v55 v56) => Conv NONE []
    | SOME (env,Let v57 v58 v59) => Conv NONE []
    | SOME (env,Letrec v60 v61) => Conv NONE []
    | SOME (env,Tannot v62 v63) => Conv NONE []
    | SOME (env,Lannot v64 v65) => Conv NONE []
    | SOME (env,Open v66 v67) => Conv NONE []
    | SOME (env,Assert v68 v69) => Conv NONE [] -/
def compiler_fun_cl (host_v : v) : v :=
  match do_opapp [compiler_fun_v, host_v] with
  | none => Conv none []
  | some v1 =>
    match v1 with
    | (env, v5) =>
      match v5 with
      | .Fun x e => Closure env x e
      | _ => Conv none []

end compiler_replProof
