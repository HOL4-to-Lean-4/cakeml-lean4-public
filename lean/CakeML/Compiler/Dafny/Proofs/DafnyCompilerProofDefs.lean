import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateDefs
import CakeML.Compiler.Dafny.DafnyFreshen
import CakeML.Compiler.Dafny.Proofs.DafnyFreshenProofDefs
import CakeML.Compiler.Dafny.DafnyRemoveAssert
import CakeML.Compiler.Dafny.Proofs.DafnyRemoveAssertProofDefs
import CakeML.Compiler.Dafny.DafnyToCakeml
import CakeML.Compiler.Dafny.Proofs.DafnyToCakemlProofDefs
import CakeML.Compiler.Dafny.DafnyCompiler
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Namespace
import CakeML.Compiler.Dafny.Vcg.DafnyVcg
import CakeML.Compiler.Dafny.ResultMonadDefs
import CakeML.Compiler.Dafny.Vcg.DafnyWpCalcDefs
import CakeML.Compiler.Dafny.Semantics.DafnyEvalRelDefs
import CakeML.Basis.Pure.Mlint
import CakeML.Semantics.Ffi.Ffi

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_compilerProof
open HOL
open dafny_ast (exp member_decl member_name program statement type)
open dafny_eval_rel (eval_exp)
open dafny_freshenProof (is_fresh_stmt no_shadow)
open dafny_semanticPrimitives (heap_value value)
open dafny_to_cakemlProof (no_assert_member)
open dafny_vcg (vcg)
open dafny_wp_calc (dest_Vars locals_ok mod_loc state_inv strict_locals_ok)
open ffi (ffi_state)
open mlstring (mlstring)
open primTypes (prim_sem_env)
open semanticPrimitives (v)

/- HOL4: ∀ffi ck. cml_init_state ffi ck = FST (THE (prim_sem_env ffi)) with clock := ck -/
def cml_init_state {α : Type} [Nonempty α] (ffi : ffi_state α) (ck : Nat) : semanticPrimitives.state α :=
  { Prod.fst (THE (prim_sem_env ffi)) with clock := ck }

/- HOL4: ∀ffi. cml_init_env ffi = SND (THE (prim_sem_env ffi)) -/
def cml_init_env {α : Type} [Nonempty α] (ffi : ffi_state α) : semanticPrimitives.sem_env v :=
  Prod.snd (THE (prim_sem_env ffi))

/- HOL4: ∀members. no_assert (Program members) ⇔ EVERY no_assert_member members -/
def no_assert : program → Prop
  | program.Program members => EVERY no_assert_member members

/- HOL4: ∀s_locals mods mod_vars mod_locs.
    mods_ok s_locals mods mod_vars mod_locs ⇔
    dest_Vars mods = INR mod_vars ∧ LIST_REL (mod_loc s_locals) mod_vars mod_locs -/
def mods_ok (s_locals : List (mlstring × Option value)) (mods : List exp) (mod_vars : List mlstring) (mod_locs : List (Nat × Nat × type)) : Prop :=
  dest_Vars mods = Sum.inr mod_vars ∧ LIST_REL (mod_loc s_locals) mod_vars mod_locs

/- HOL4: ∀prog. vc_ok prog ⇔ ∃vcs. vcg prog = INR vcs ∧ EVERY (λ(vs,p). forall vs p) vcs -/
def vc_ok (prog : program) : Prop :=
  ∃ vcs, vcg prog = Sum.inr vcs ∧ EVERY (fun (vs, p) => dafny_wp_calc.forall vs p) vcs

/- HOL4: ∀s env outs. can_read_outs s env outs ⇔ ∃out_vs. LIST_REL (eval_exp s env) (MAP (Var ∘ FST) outs) out_vs -/
def can_read_outs {α : Type} (s : dafny_semanticPrimitives.state) (env : dafny_semanticPrimitives.sem_env) (outs : List (mlstring × α)) : Prop :=
  ∃ out_vs, LIST_REL (eval_exp s env) (MAP (exp.Var ∘ Prod.fst) outs) out_vs

/- HOL4: ∀s ins outs.
    state_ok s ins outs ⇔
    s.locals_old = s.locals ∧ s.heap_old = s.heap ∧ state_inv s ∧ strict_locals_ok ins s.locals ∧
    locals_ok outs s.locals -/
def state_ok (s : dafny_semanticPrimitives.state) (ins : List (mlstring × type)) (outs : List (mlstring × type)) : Prop :=
  dafny_semanticPrimitives.state.locals_old s = dafny_semanticPrimitives.state.locals s ∧
    dafny_semanticPrimitives.state.heap_old s = dafny_semanticPrimitives.state.heap s ∧
      state_inv s ∧
        strict_locals_ok ins (dafny_semanticPrimitives.state.locals s) ∧
          locals_ok outs (dafny_semanticPrimitives.state.locals s)

/- HOL4: ∀s_locals stmt. stmt_ok s_locals stmt ⇔ is_fresh_stmt stmt ∧ no_shadow (set (MAP FST s_locals)) stmt -/
def stmt_ok {α : Type} (s_locals : List (mlstring × α)) (stmt : statement) : Prop :=
  is_fresh_stmt stmt ∧ no_shadow (LIST_TO_SET (MAP Prod.fst s_locals)) stmt

/- HOL4: ∀members. no_overload (Program members) ⇔ ALL_DISTINCT (MAP member_name members) -/
def no_overload : program → Prop
  | program.Program members => ALL_DISTINCT (MAP member_name members)

end dafny_compilerProof
