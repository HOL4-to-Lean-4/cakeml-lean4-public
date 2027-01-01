import CakeML.Replay.FromWordProofs0
import CakeML.Replay.FromWordProofs1
import CakeML.Replay.FromWordProofs2
import CakeML.Replay.FromWordProofs3
/-! `parse_clos_conf_def` and `extend_conf_def` of HOL4's theory `compiler_common`, for the released functions.

The pack with the facts of earlier theories holds these two equations for its own copies `K4c.compiler_common.…`, which an earlier
translation had made. The proofs of `from_wordProg` were made later, for the released functions. The statements below are those of the
pack with the released functions in place of the copies, and Lean's kernel checks the proofs. `FromWordProofs35` and `FromWordProofs41` use them. -/
open Lean Meta Elab Command
namespace compiler_common
open Classical
open HOL
open ag32_config (ag32_backend_config)
open ag32_target (ag32_config)
open arm7_config (arm7_backend_config)
open arm7_target (arm7_config)
open arm8_config (arm8_backend_config)
open arm8_target (arm8_config)
open asm (arch_width arch_width_bits asm_config)
open backend_common (word_shift)
open clos_known (default_inline_factor default_max_body_size mk_config)
open clos_to_bvl (max_app_limit)
open data_to_word (Generational None Simple gc_kind shift_length)
open export_ag32 (ag32_export)
open export_arm7 (arm7_export)
open export_arm8 (arm8_export)
open export_mips (mips_export)
open export_riscv (riscv_export)
open export_x64 (x64_export)
open lexer_impl (num_from_dec_string_alt)
open location (Locs locn locs)
open mips_config (mips_backend_config)
open mips_target (mips_config)
open misc (app_list)
open mlint (num_to_str)
open mlstring (concat explode extract implode isPrefix mlstring strcat strlen strsub substring)
open presLang (tap_config)
open riscv_config (riscv_backend_config)
open riscv_target (riscv_config)
open x64_config (x64_backend_config)
open x64_target (x64_config)
/-- `parse_clos_conf` with an arbitrary way of deciding the bound on `max_app`: HOL4 decides every condition classically -/
private noncomputable def parseWith (D : ∀ n : Nat, Decidable (0 < n ∧ n ≤ max_app_limit)) (ls : List mlstring) (clos : clos_to_bvl.config) : clos_to_bvl.config ⊕ mlstring :=
  let multi := find_bool (implode (lit "--multi=")) ls (clos_to_bvl.config.do_mti clos);
  let known := find_bool (implode (lit "--known=")) ls (IS_SOME (clos_to_bvl.config.known_conf clos));
  let inline_factor := find_num (implode (lit "--inline_factor=")) ls default_inline_factor;
  let call := find_bool (implode (lit "--call=")) ls (clos_to_bvl.config.do_call clos);
  let maxapp :=
    match find_num (implode (lit "--max_app=")) ls (clos_to_bvl.config.max_app clos) with
    | .inl n =>
      @ite _ (0 < n ∧ n ≤ max_app_limit) (D n) (Sum.inl n) (Sum.inr (implode (lit "--max_app must be between 1 and 1000")))
    | .inr v3 => Sum.inr v3;
  match (multi, known, inline_factor, call, maxapp) with
  | (v2, v4) =>
    match v2 with
    | .inl v7 =>
      (match v4 with
      | (v11, v12) =>
        match v11 with
        | .inl v15 =>
          (match v12 with
          | (v19, v20) =>
            match v19 with
            | .inl v23 =>
              (match v20 with
              | (v27, v28) =>
                match v27 with
                | .inl v31 =>
                  (match v28 with
                  | .inl v35 =>
                    (if v15 then
                      let max_body_size :=
                        find_num (implode (lit "--max_body_size=")) ls (default_max_body_size v35 v23);
                      match max_body_size with
                      | .inl x =>
                        Sum.inl
                          (clos_to_bvl.config.do_mti_fupd (K v7)
                            (clos_to_bvl.config.known_conf_fupd (K (some (mk_config x v23)))
                              (clos_to_bvl.config.do_call_fupd (K v31) (clos_to_bvl.config.max_app_fupd (K v35) clos))))
                      | .inr _ => Sum.inr (concat [get_err_str max_body_size])
                    else
                      Sum.inl
                        (clos_to_bvl.config.do_mti_fupd (K v7)
                          (clos_to_bvl.config.known_conf_fupd (K none)
                            (clos_to_bvl.config.do_call_fupd (K v31) (clos_to_bvl.config.max_app_fupd (K v35) clos)))))
                  | .inr _ =>
                    Sum.inr
                      (concat
                        [get_err_str multi, get_err_str known, get_err_str inline_factor, get_err_str call,
                          get_err_str maxapp]))
                | .inr _ =>
                  Sum.inr
                    (concat
                      [get_err_str multi, get_err_str known, get_err_str inline_factor, get_err_str call,
                        get_err_str maxapp]))
            | .inr _ =>
              Sum.inr
                (concat
                  [get_err_str multi, get_err_str known, get_err_str inline_factor, get_err_str call,
                    get_err_str maxapp]))
        | .inr _ =>
          Sum.inr
            (concat
              [get_err_str multi, get_err_str known, get_err_str inline_factor, get_err_str call, get_err_str maxapp]))
    | .inr _ =>
      Sum.inr
        (concat [get_err_str multi, get_err_str known, get_err_str inline_factor, get_err_str call, get_err_str maxapp])

private theorem parse_with (D : ∀ n : Nat, Decidable (0 < n ∧ n ≤ max_app_limit)) (ls : List mlstring) (clos : clos_to_bvl.config) :
    parse_clos_conf ls clos = parseWith D ls clos := by
  have h : D = fun n => @instDecidableAnd _ _ (Nat.decLt 0 n) (Nat.decLe n max_app_limit) := funext fun _ => Subsingleton.elim _ _
  rw [h]; rfl
end compiler_common

set_option maxRecDepth 100000 in
run_cmd liftTermElabM do
  let put (old new : Name) (proof : Expr → Array Expr → MetaM Expr) := do
    let i ← getConstInfo old
    let t := i.type.replace fun
      | .const ``K4c.compiler_common.parse_clos_conf ls => some (.const ``compiler_common.parse_clos_conf ls)
      | .const ``K4c.compiler_common.extend_conf ls => some (.const ``compiler_common.extend_conf ls)
      | _ => none
    let rec go (t : Expr) (xs : Array Expr) : MetaM Expr := do
      if t.isAppOfArity ``KolRaw.All 2 then
        let .lam n d b bi := t.appArg! | throwError "no variable"
        withLocalDecl n bi d fun x => do mkLambdaFVars #[x] (← go (b.instantiate1 x) (xs.push x))
      else proof t xs
    addDecl (.thmDecl { name := new, levelParams := i.levelParams, type := t, value := ← go t #[] })
  put ``K4.compiler_common.extend_conf_def `K4.compiler_common.extend_conf_dex fun t _ => mkEqRefl t.appFn!.appArg!
  put ``K4.compiler_common.parse_clos_conf_def `K4.compiler_common.parse_clos_conf_dex fun _ xs => do
    let D := .lam `n (mkConst ``Nat) (mkApp (mkConst ``Classical.propDecidable) (← do
      let f ← getConstInfoDefn (mkPrivateName (← getEnv) `compiler_common.parseWith)
      return f.type.bindingDomain!.bindingBody!.appArg!)) .default
    return mkAppN (mkConst (mkPrivateName (← getEnv) `compiler_common.parse_with)) (#[D] ++ xs)
