import CakeML.Aux.M17PartW.Multi
import CakeML.Aux.M17PartW.Op
open Classical
noncomputable section
namespace Aux.M17PartW
open HOL bvi_to_data
open semanticPrimitives (Rerr Rval Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open bviSem (Ret Exn)
open sptree (lookup)
variable {α β : Type}

variable {m : Model} {s s' : B α β} {t u w : D α β} {n i j : Nat}
  {env vs : List W} {live corr ks js : Names} {r : BR} {tail : Prop}
  {p q : dataLang.prog} {d : DR} {x y z : bvi.exp} {xs : List bvi.exp}

/-- Simulation for an arbitrary initial environment and live set.

The induction follows source evaluation, so its hypotheses cover calls through
the code table as well as subexpressions. On ordinary completion, `Run` carries
a `Frame` preserving the live and environment variables. On early exit, `Done`
relates the results and records which stack or exception handler was used.

The shared proof file defines the value conversion and the primitive lemmas.
Passing these as `Model`, `Laws` and `Ops` keeps the imports acyclic. -/
theorem simulate (laws : Laws m α β) (ops : Ops m α β) (xs : List bvi.exp)
    (env : List W) (s : B α β) : Sim m xs env s := by
  refine bviSem.evaluate_ind (κ := α) (φ := β) (fun (xs,env,s) => Sim m xs env s)
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ xs env s
  · exact fun _ _ => simNil
  · rintro x y xs env s ⟨rest,ih⟩
    exact simCons ih (fun vs u e => rest _ u vs ⟨e,rfl⟩)
  · exact fun n _ _ => simVar n
  · rintro x y z env s ⟨neg,pos,ih⟩
    exact simIf laws.bool ih (fun vs u e h => pos _ u vs ⟨e,rfl,h⟩)
      (fun vs u e h₁ h₂ => neg _ u vs ⟨e,rfl,h₁,h₂⟩)
  · rintro xs x env s ⟨body,ih⟩
    exact simLet ih (fun vs u e => body _ u vs ⟨e,rfl⟩)
  · exact fun _ _ _ ih => simRaise ih
  · exact fun _ _ _ ih => simReturn ih
  · exact fun op _ _ _ ih => simOp ops op ih
  · exact fun _ _ _ ih => simTick ih
  · intro loc idx env s ih
    exact simForce laws loc idx (fun v args x lt ht hf hz =>
      ih _ _ _ _ args x ⟨lt,rfl,ht,rfl,hf,rfl,hz⟩)
  · rintro ticks dest xs handler env s ⟨handle,body,ih⟩
    by_cases bad : dest = none ∧ handler.isSome
    · intro ev a sing g hc
      rw [bviSem.evaluate,if_pos bad] at ev
      cases ev; exact (g.1 rfl).elim
    exact simCall laws ticks dest handler (ih bad)
      (fun vs s₁ args x e f hz => body _ s₁ vs _ args x ⟨bad,e,rfl,f,rfl,hz⟩)
      (fun vs s₁ args x v s₂ y e f hz ec he => handle _ s₁ vs _ args x _ s₂ _ _ v y
        ⟨bad,e,rfl,f,rfl,hz,ec,rfl,rfl,rfl,he⟩)
  · rintro rets ticks dest xs y env s ⟨cont,body,ih⟩
    exact simLetCall laws rets ticks dest ih
      (fun vs s₁ args x e f hz => body _ s₁ vs _ args x ⟨e,rfl,f,rfl,hz⟩)
      (fun vs s₁ args x ws s₂ e f hz ec le => cont _ s₁ vs _ args x _ s₂ _ _ ws
        ⟨e,rfl,f,rfl,hz,ec,rfl,rfl,rfl,le⟩)

theorem preserve (h : Keep t.locals u.locals (live ++ corr)) (k : Nat) (x : V)
    (e : lookup k t.locals = some x ∧ (¬MEM k live → MEM k corr)) : lookup k u.locals = some x := by
  rw [h k (by rw [List.mem_append]; exact or_iff_not_imp_left.mpr e.2),e.1]

end Aux.M17PartW
