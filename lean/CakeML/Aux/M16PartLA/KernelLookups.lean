import CakeML.Candle.Prover.CandleKernelProg

namespace Aux.M16PartLA
open HOL semanticPrimitives
open ml_hol_kernel_funsProg (ml_hol_kernel_funsProg_env_4)
open mlstring (mlstring mlit)
open «namespace» (nsLookup Short nsBind Bind)
open ml_prog (merge_env init_env)

def chars : mlstring → HOL.string
  | .implode xs => xs

theorem firstBind {k : mlstring} {x : v} {env : env_val} :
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

end Aux.M16PartLA
