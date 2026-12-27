import CakeML.Candle.Prover.CandleKernelProg

namespace Aux.M16PartL
open HOL semanticPrimitives
open ml_hol_kernel_funsProg (ml_hol_kernel_funsProg_env_4)
open mlstring (mlstring mlit)
open «namespace» (nsLookup Short nsBind Bind)
open ml_prog (merge_env init_env)

def chars : mlstring → HOL.string
  | .implode xs => xs

theorem lookupBind {k : mlstring} {x : v} {env : env_val} :
    nsLookup (nsBind k x env) (Short k) = some x := by
  cases env
  simp [nsBind, nsLookup, ALOOKUP]

theorem skipBind {k q : mlstring} {x y : v} {env : env_val}
    (hne : chars k ≠ chars q) (h : nsLookup env (Short q) = some y) :
    nsLookup (nsBind k x env) (Short q) = some y := by
  have hk : k ≠ q := fun he => hne (congrArg chars he)
  cases env
  simpa [nsBind, nsLookup, ALOOKUP, hk] using h

theorem lookupCtor {q : mlstring} {cs ms} {d : Nat × stamp}
    (h : ALOOKUP cs q = some d) :
    nsLookup (Bind cs ms : env_ctor) (Short q) = some d := by
  exact h

theorem skipCtor {k q : mlstring} {x y : Nat × stamp} {cs}
    (hne : chars k ≠ chars q) (h : ALOOKUP cs q = some y) :
    ALOOKUP ((k,x)::cs) q = some y := by
  have hk : k ≠ q := fun he => hne (congrArg chars he)
  simpa [ALOOKUP, hk] using h

theorem firstCtor {k : mlstring} {x : Nat × stamp} {cs} :
    ALOOKUP ((k,x)::cs) k = some x := by
  simp [ALOOKUP]

noncomputable def kernelCtors := (merge_env ml_hol_kernel_funsProg_env_4 init_env).c

theorem kernelConst :
    nsLookup kernelCtors (Short (mlit "Const")) =
      some (2, TypeStamp (mlit "Const") 42 1) := by
  apply lookupCtor
  repeat (apply skipCtor; decide)
  exact firstCtor

theorem kernelTyvar :
    nsLookup kernelCtors (Short (mlit "Tyvar")) =
      some (1, TypeStamp (mlit "Tyvar") 41 0) := by
  apply lookupCtor
  repeat (apply skipCtor; decide)
  exact firstCtor

theorem kernelSequent :
    nsLookup kernelCtors (Short (mlit "Sequent")) =
      some (2, TypeStamp (mlit "Sequent") 43 0) := by
  apply lookupCtor
  repeat (apply skipCtor; decide)
  exact firstCtor

open evaluate (evaluate fix_clock)
open ast (App If Ident Lit IntLit Test Compare Leq IntT exp)
open ml_translator (INT)

theorem nonIntTest {x : v} (h : ¬ ∃ n, INT n x) :
    do_test (Compare Leq) IntT (Litv (IntLit 0)) x = Eq_type_error := by
  cases x with
  | Litv l =>
    cases l with
    | IntLit n => exact (h ⟨n, rfl⟩).elim
    | _ => rfl
  | _ => rfl

theorem compareIntHead {α : Type} (s : state α) (env : sem_env v)
    (k : mlstring) (yes no : exp) (s' : state α) (res : result (List v) v) (x : v)
    (he : evaluate s env
      [If (App (Test (Compare Leq) IntT) [Lit (IntLit 0), Ident (Short k)]) yes no] =
        (s', res))
    (hk : nsLookup env.v (Short k) = some x) :
    (s' = s ∧ res = Rerr (Rabort Rtype_error)) ∨ ∃ n, INT n x := by
  by_cases hx : ∃ n, INT n x
  · exact Or.inr hx
  have happ : do_app (s.refs, s.ffi) (Test (Compare Leq) IntT) [Litv (IntLit 0), x] =
      none := by
    change (match do_test (Compare Leq) IntT (Litv (IntLit 0)) x with
      | Eq_type_error => none
      | Eq_val b => some ((s.refs, s.ffi), (Rval (Boolv b) : result v v))) = none
    rw [nonIntTest hx]
  have hvar : evaluate s env [Ident (Short k)] = (s, Rval [x]) := by
    rw [evaluate, hk]
  have hlit : evaluate s env [Lit (IntLit 0)] = (s, Rval [Litv (IntLit 0)]) := by
    rw [evaluate]
  have hfix {γ : Type} (r : γ) : fix_clock s (s, r) = (s, r) := by
    simp [fix_clock]
  have hargs : evaluate s env [Ident (Short k), Lit (IntLit 0)] =
      (s, Rval [x, Litv (IntLit 0)]) := by
    rw [evaluate, hvar, hfix]
    simp only [hlit, HD]
  have htest : evaluate s env
      [App (Test (Compare Leq) IntT) [Lit (IntLit 0), Ident (Short k)]] =
        (s, Rerr (Rabort Rtype_error)) := by
    rw [evaluate, show REVERSE [Lit (IntLit 0), Ident (Short k)] =
      [Ident (Short k), Lit (IntLit 0)] from rfl, hargs, hfix]
    simp only [reduceCtorEq, ↓reduceIte,
      show REVERSE [x, Litv (IntLit 0)] = [Litv (IntLit 0), x] from rfl, happ]
  rw [evaluate, htest, hfix] at he
  simp only [Prod.mk.injEq] at he
  exact Or.inl ⟨he.1.symm, he.2.symm⟩

end Aux.M16PartL
