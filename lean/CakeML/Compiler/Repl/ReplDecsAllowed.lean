import CakeML.Candle.Prover.CandleProverInv

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_decs_allowed
open HOL
open ast (dec)
open candle_prover_inv (safe_dec)

/- HOL4: ∀decs. decs_allowed decs ⇔ EVERY safe_dec decs -/
def decs_allowed (decs : List dec) : Prop := EVERY safe_dec decs

end repl_decs_allowed

namespace repl_decs_allowed
open HOL
open ast (App Con FFI exp op)
open ast_extras (every_exp)
open candle_kernel_vals (kernel_ctors kernel_ffi)
open candle_prover_inv (safe_exp)
open mlstring (implode mlstring)

/- HOL4: safe_exp =
  every_exp
    (λx. pmatch x of Con opt xs => case opt of NONE => T | SOME id => (let n = id_to_n id in n ∉ kernel_ctors) | App op xs' => op ≠ FFI kernel_ffi | _ => T) -/
theorem safe_exp_pmatch_lemma :
    safe_exp =
      every_exp fun x =>
        PMATCH x
          [PMATCH_ROW (fun (opt, xs) => Con opt xs) (fun (_, _) => True) fun (opt, _) =>
              match opt with
              | none => True
              | some id =>
                let n := «namespace».id_to_n id;
                ¬IN n kernel_ctors,
            PMATCH_ROW (fun (op, xs') => App op xs') (fun (_, _) => True) fun (op, _) => ¬op = FFI kernel_ffi,
            PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => True] := by
  have pick {α : Type} (x : α) : option_some (fun y => y = x) = some x := by
    letI : Nonempty α := ⟨x⟩
    have h : ∃ y, y = x := ⟨x, rfl⟩
    rw [option_some, dif_pos h]
    exact congrArg some (Classical.epsilon_spec h)
  have miss {α : Type} : option_some (fun _ : α => False) = none := by
    simp [option_some]
  unfold safe_exp
  apply congrArg every_exp
  funext e
  simp only [PMATCH, PMATCH_ROW]
  unfold PMATCH_ROW_COND
  cases e <;> simp [pick, miss, ← Prod.mk.injEq]
  all_goals split <;> simp_all

/- HOL4: safe_exp =
  every_exp
    (λx.
       PMATCH x
         [PMATCH_ROW (λ(opt,_0). Con opt _0) (λ(opt,_0). T)
            (λ(opt,_0).
               case opt of
                 NONE => T
               | SOME id =>
                 (let
                    n = id_to_n id
                  in
                    n ≠ «Tyapp» ∧ n ≠ «Tyvar» ∧ n ≠ «Abs» ∧ n ≠ «Comb» ∧ n ≠ «Const» ∧ n ≠ «Var» ∧ n ≠ «Sequent»));
          PMATCH_ROW (λ(op,_0). App op _0) (λ(op,_0). T) (λ(op,_0). op ≠ FFI «kernel_ffi»);
          PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. T)]) -/
theorem safe_exp_pmatch :
    safe_exp =
      every_exp fun x =>
        PMATCH x
          [PMATCH_ROW (fun (opt, _0) => Con opt _0) (fun (_, _) => True) fun (opt, _) =>
              match opt with
              | none => True
              | some id =>
                let n := «namespace».id_to_n id;
                ¬n = implode (lit "Tyapp") ∧
                  ¬n = implode (lit "Tyvar") ∧
                    ¬n = implode (lit "Abs") ∧
                      ¬n = implode (lit "Comb") ∧
                        ¬n = implode (lit "Const") ∧ ¬n = implode (lit "Var") ∧ ¬n = implode (lit "Sequent"),
            PMATCH_ROW (fun (op, _0) => App op _0) (fun (_, _) => True) fun (op, _) =>
              ¬op = FFI (implode (lit "kernel_ffi")),
            PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => True] := by
  rw [safe_exp_pmatch_lemma]
  simp [kernel_ctors, IN, INSERT, UNION, EMPTY, candle_kernel_vals.kernel_ffi, and_assoc]

end repl_decs_allowed
