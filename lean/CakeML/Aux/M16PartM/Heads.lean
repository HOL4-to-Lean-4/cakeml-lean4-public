import CakeML.Candle.Prover.CandleKernelProg

namespace Aux.M16PartM
open HOL semanticPrimitives ml_hol_kernel_funsProg
open mlstring (mlstring)

def isFunction : v → Prop
  | .Closure .. | .Recclosure .. => True
  | _ => False

def functions (s : v → Prop) : Prop := ∀ x, IN x s → isFunction x

theorem insertFun {x : v} {s : v → Prop} (hx : isFunction x) (hs : functions s) :
    functions (INSERT x s) := by
  intro y hy
  rcases hy with rfl | h
  · exact hx
  · exact hs _ h

theorem emptyFun : functions EMPTY := fun _ h => False.elim h

theorem typeStamp {t : holSyntax.type} {x : v} (h : TYPE_TYPE t x) :
    ∃ n i xs, x = Conv (some (TypeStamp n 41 i)) xs := by
  cases t <;> simp only [TYPE_TYPE, TYPE_v] at h <;> exact ⟨_, _, _, h⟩

theorem termStamp {t : holSyntax.term} {x : v} (h : TERM_TYPE t x) :
    ∃ n i xs, x = Conv (some (TypeStamp n 42 i)) xs := by
  cases t <;> simp only [TERM_TYPE] at h <;>
    obtain ⟨a, b, he, _⟩ := h <;> exact ⟨_, _, _, he⟩

theorem thmStamp {t : holKernel.thm} {x : v} (h : THM_TYPE t x) :
    ∃ n i xs, x = Conv (some (TypeStamp n 43 i)) xs := by
  cases t
  obtain ⟨a, b, he, _⟩ := h
  exact ⟨_, _, _, he⟩

open «namespace» (nsLookup Short nsBind Bind)
open mlstring (mlit)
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

noncomputable def computeCtors := «namespace».nsAppend candle_kernelProg.candle_kernelProg_env_55.c kernelCtors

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

theorem computeConst :
    nsLookup computeCtors (Short (mlit "Const")) =
      some (2, TypeStamp (mlit "Const") 42 1) := by
  apply lookupCtor
  repeat (apply skipCtor; decide)
  exact firstCtor

theorem computeSequent :
    nsLookup computeCtors (Short (mlit "Sequent")) =
      some (2, TypeStamp (mlit "Sequent") 43 0) := by
  apply lookupCtor
  repeat (apply skipCtor; decide)
  exact firstCtor

end Aux.M16PartM
