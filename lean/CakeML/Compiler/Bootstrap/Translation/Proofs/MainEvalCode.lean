import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromWordProgThms1
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromWordProgThms2
import CakeML.Compiler.Bootstrap.Translation.Proofs.FromWordProgThms3
import CakeML.Compiler.Bootstrap.Translation.Proofs.HolBaseProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.ExplorerProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.DecProgThms
import CakeML.Aux.MCUPartC.Tactic
import CakeML.Basis.ListProgSaved
import CakeML.Basis.StringProgSaved
import CakeML.Basis.OptionProgSaved
import CakeML.Translator.StdPreludeSaved
import CakeML.Aux.MCUPartC.WordRules
set_option maxRecDepth 100000
/-!
# Local functions of HOL4's `compiler_mainProg`: `ws_to_chars`, `bitmap_to_word64` and `full_compile_single_for_eval`

HOL4 translates them inside the module; `compiler_for_eval` calls them.
-/
noncomputable section
open Classical
namespace compiler_mainProg
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Aux.MCUPartC Aux.MCUPartA Aux.M7PartE
open HOL
open AstProg (DEC_TYPE)
open addPrintVals (type_names)
open asm (asm_config)
open ast (App Con Eval Fun Handle Ident If Let Lit Mat Opapp Pcon Pvar Raise StrLit dec exp op pat)
open backend (compile_inc_progs_for_eval config)
open compiler_commonProg (compiler_commonProg_env_48)
open from_labProg (BACKEND_CONFIG_TYPE)
open infer (inf_env)
open inferProg (INFER_INF_ENV_TYPE)
open ml_prog (init_env merge_env nsLookup_Mod1 nsLookup_Short)
open ml_translator (Arrow BOOL LIST_TYPE NUM PAIR_TYPE STRING_TYPE WORD)
open mlstring (implode mlstring)
open printingProg (ADDPRINTVALS_TYPE_NAMES_TYPE)
open repl_check_and_tweak (check_and_tweak roll_back)
open repl_init_types (repl_init_types)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp v)
open std_prelude (OPTION_TYPE SUM_TYPE)

open Lean Elab Tactic Meta in
/-- an equation between a computation and its result, decided by the kernel alone (as `kernel_rfl` in
    `DecodeProgDirect.lean`); unknown parts of the result are found by kernel reduction -/
elab "kernel_rfl" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (ty, a, b) := t.eq? | throwError "not an equation"
  if b.hasExprMVar then
    let .ok r := Kernel.whnf (← getEnv) (← getLCtx) a | throwError "kernel_rfl: stuck"
    unless ← isDefEq b r do throwError "kernel_rfl: {r}"
  g.assign (mkApp2 (.const ``Eq.refl [1]) ty (← instantiateMVars a))

/-! local certificates that `compiler_for_eval` calls -/

theorem letFFI {env : sem_env semanticPrimitives.v} {n : mlstring.mlstring} {t : mlstring.mlstring} {b : ast.exp} {Q : semanticPrimitives.v → Prop}
    (h : ∀ u, ml_translator.Eval (ml_prog.write n u env) b Q) :
    ml_translator.Eval env (ast.exp.Let (some n) (ast.exp.App (ast.op.FFI (mlstring.mlit ""))
      [ast.exp.Lit (ast.lit.StrLit t), ast.exp.App ast.op.Aw8alloc
        [ast.exp.Lit (ast.lit.IntLit 0), ast.exp.Lit (ast.lit.Word8 0)]]) b) Q :=
  letE (ml_translator.Eval_empty_ffi env _ t (strE t)) (fun u _ => h u)

theorem bitmap_to_word64_cert :
    Arrow ml_translator.NUM ml_translator.WORD bitmap_to_word64 compiler_mainprog_bitmap_to_word64_v :=
  clA fun _ _ h => Aux.MCUPartC.fromInt64 (varE rfl h)

theorem ws_to_chars_cert :
    Arrow (LIST_TYPE ml_translator.WORD) (LIST_TYPE ml_translator.CHAR) semanticPrimitives.ws_to_chars
      semanticprimitives_ws_to_chars_v := by
  intro xs
  induction xs with
  | nil =>
    refine recE rfl rfl fun u h => matE (varE (P := fun w => LIST_TYPE ml_translator.WORD [] w) rfl h) fun w hw => ?_
    have e : w = Conv (some (TypeStamp (mlstring.mlit "[]") 1 0)) [] := hw
    subst e
    exact ⟨_, _, by rfl, nilE rfl⟩
  | cons x xs ih =>
    refine recE rfl rfl fun u h => matE (varE (P := fun w => LIST_TYPE ml_translator.WORD (x :: xs) w) rfl h) fun w hw => ?_
    obtain ⟨u1, u2, rfl, h1, h2⟩ := hw
    refine ⟨_, _, by rfl, ?_⟩
    show ml_translator.Eval _ _ (LIST_TYPE ml_translator.CHAR (HOL.CHR (HOL.w2n x) :: semanticPrimitives.ws_to_chars xs))
    refine consE (by kernel_rfl) (chrE (Aux.MCUPartC.toInt8 (varE rfl h1)) ?_)
      (apE (P := LIST_TYPE ml_translator.WORD xs) (varE (w := semanticprimitives_ws_to_chars_v) (by kernel_rfl) ih)
        (varE rfl h2))
    exact Nat.lt_of_lt_of_eq x.isLt (show 2 ^ dimindex (Fin 8) = 256 by rw [_root_.Aux.dimindex_8])

theorem arr7 {α β γ δ ε ζ η θ : Type} {A : α → semanticPrimitives.v → Prop} {B : β → semanticPrimitives.v → Prop}
    {C : γ → semanticPrimitives.v → Prop} {D : δ → semanticPrimitives.v → Prop} {E : ε → semanticPrimitives.v → Prop}
    {F : ζ → semanticPrimitives.v → Prop} {G : η → semanticPrimitives.v → Prop} {H : θ → semanticPrimitives.v → Prop}
    {f : α → β → γ → δ → ε → ζ → η → θ} {u : semanticPrimitives.v} {x : α} {y : β} {z : γ} {t : δ} {r : ε} {q : ζ}
    {m : η} (h : Arrow A (Arrow B (Arrow C (Arrow D (Arrow E (Arrow F (Arrow G H)))))) f u) :
    Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (Ap (E r) (Ap (F q) (Ap (G m) (H (f x y z t r q m)))))))) u :=
  ap_mono (h x) fun _ h => arr6 h

theorem full_compile_single_cert :
    Arrow ml_translator.NUM (Arrow ml_translator.BOOL (Arrow ml_translator.NUM (Arrow ml_translator.NUM
      (Arrow ag32Prog.ASM_ASM_CONFIG_TYPE
        (Arrow (PAIR_TYPE (PAIR_TYPE ml_translator.NUM (PAIR_TYPE ml_translator.NUM
              (PAIR_TYPE from_wordProg.WORDLANG_PROG_TYPE explorerProg.BACKEND_COMMON_METADATA_TYPE)))
            (OPTION_TYPE (hol_baseProg.SPTREE_SPT_TYPE ml_translator.NUM)))
          (PAIR_TYPE ml_translator.NUM (PAIR_TYPE ml_translator.NUM
            (PAIR_TYPE from_wordProg.WORDLANG_PROG_TYPE explorerProg.BACKEND_COMMON_METADATA_TYPE))))))))
      (fun bits two regs alg c p => word_to_word.full_compile_single_for_eval bits two regs alg c p)
      word_to_word_full_compile_single_for_eval_v := by
  refine clA fun bits _ h35 => funA fun two _ h39 => funA fun regs _ h38 => funA fun alg _ h34 =>
    funA fun c _ h36 => funA fun p _ h37 => ?_
  obtain ⟨⟨n, a, prog, md⟩, col⟩ := p
  simp only [ml_translator.PAIR_TYPE] at h37
  obtain ⟨_, _, rfl, ⟨_, _, rfl, h30, _, _, rfl, h28, _, _, rfl, h26, h25⟩, h31⟩ := h37
  refine letE (varE (P := fun w => w = Conv none [Conv none [_, Conv none [_, Conv none [_, _]]], _])
    (by kernel_rfl) rfl)
    fun _ e => ?_
  subst e
  refine matV (by kernel_rfl) (by kernel_rfl) ?_
  refine apE (P := OPTION_TYPE (hol_baseProg.SPTREE_SPT_TYPE ml_translator.NUM) col) ?_ (varE (by kernel_rfl) h31)
  refine matV (by kernel_rfl) (by kernel_rfl) ?_
  refine matV (by kernel_rfl) (by kernel_rfl) ?_
  refine matV (by kernel_rfl) (by kernel_rfl) ?_
  refine funE fun _ h24 => ?_
  refine letE (apE (apE (varE (by kernel_rfl) (arr2 from_wordProg.word_simp_compile_exp_v_thm)) (varE (by kernel_rfl) h35)) (varE (by kernel_rfl) h26))
    fun _ h23 => ?_
  refine letFFI fun _ => ?_
  refine letE (numAdd (apE (apE (varE (by kernel_rfl) (arr2 from_wordProg.wordlang_max_var_v_thm)) (varE (by kernel_rfl) h35)) (varE (by kernel_rfl) h23))
    (litNum 1 (by decide))) fun _ h21 => ?_
  refine letE (apE (apE (apE (apE (varE (by kernel_rfl) (arr4 from_wordProg.word_inst_inst_select_v_thm)) (varE (by kernel_rfl) h35))
    (varE (by kernel_rfl) h36)) (varE (by kernel_rfl) h21)) (varE (by kernel_rfl) h23)) fun _ h20 => ?_
  refine letFFI fun _ => ?_
  refine letE (apE (apE (apE (varE (by kernel_rfl) (arr3 from_wordProg.word_alloc_full_ssa_cc_trans_v_thm)) (varE (by kernel_rfl) h35))
    (varE (by kernel_rfl) h28)) (varE (by kernel_rfl) h20)) fun _ h18 => ?_
  refine letFFI fun _ => ?_
  refine letE (apE (apE (varE (by kernel_rfl) (arr2 from_wordProg.word_alloc_remove_dead_prog_v_thm)) (varE (by kernel_rfl) h35))
    (varE (by kernel_rfl) h18)) fun _ h16 => ?_
  refine letFFI fun _ => ?_
  refine letE (apE (varE (by kernel_rfl) (arr1 from_wordProg.word_cse_word_common_subexp_elim_v_thm)) (varE (by kernel_rfl) h16))
    fun _ h14 => ?_
  refine letFFI fun _ => ?_
  refine letE (apE (varE (by kernel_rfl) (arr1 from_wordProg.word_copy_copy_prop_v_thm)) (varE (by kernel_rfl) h14)) fun _ h12 => ?_
  refine letFFI fun _ => ?_
  refine letE (apE (apE (varE (by kernel_rfl) (arr2 from_wordProg.word_inst_three_to_two_reg_prog_v_thm)) (varE (by kernel_rfl) h39))
    (varE (by kernel_rfl) h12)) fun _ h10 => ?_
  refine letFFI fun _ => ?_
  refine letE (apE (varE (by kernel_rfl) (arr1 from_wordProg.word_unreach_remove_unreach_v_thm)) (varE (by kernel_rfl) h10)) fun _ h8 => ?_
  refine letFFI fun _ => ?_
  refine letE (apE (apE (varE (by kernel_rfl) (arr2 from_wordProg.word_alloc_remove_dead_prog_v_thm)) (varE (by kernel_rfl) h35))
    (varE (by kernel_rfl) h8)) fun _ h6 => ?_
  refine letFFI fun _ => ?_
  refine letE (apE (apE (apE (apE (apE (apE (apE (varE (by kernel_rfl) (arr7 from_wordProg.word_alloc_word_alloc_v_thm)) (varE (by kernel_rfl) h35)) (varE (by kernel_rfl) h30)) (varE (by kernel_rfl) h36)) (varE (by kernel_rfl) h34)) (varE (by kernel_rfl) h38)) (varE (by kernel_rfl) h6))
    (varE (by kernel_rfl) h24)) fun _ h4 => ?_
  refine letFFI fun _ => ?_
  refine letE (apE (varE (by kernel_rfl) (arr1 from_wordProg.word_remove_remove_must_terminate_v_thm)) (varE (by kernel_rfl) h4))
    fun _ h2 => ?_
  refine letFFI fun _ => ?_
  exact pairE (varE (by kernel_rfl) h30) (pairE (varE (by kernel_rfl) h28) (pairE (varE (by kernel_rfl) h2) (varE (by kernel_rfl) h25)))

end compiler_mainProg
