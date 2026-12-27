import CakeML.Aux.M17PartW.Handler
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

theorem Init.dec (a : Init m s t n env corr live) (k : Nat) :
    Init m (bviSem.dec_clock k s) {t with clock := t.clock - k} n env corr live :=
  ⟨a.rel.dec k,a.bound,a.vars,a.has⟩

theorem enter_zero {args : List V} {k : Nat} (h : s.clock = k) :
    Enter m (bviSem.dec_clock k s) args x timeoutB {s with clock := 0} := by
  left; simp [bviSem.dec_clock,h]

-- Use a dependent match here to agree with the equation for the source evaluator.
theorem checkedPlain (ev : (match _hc : bviSem.evaluate ([x],env,s) with
    | (.Rerr (.Rraise (.Exn v)),t) => (Rerr (Rraise (Exn v)),t)
    | (.Rerr (.Rraise (.Ret _)),t) => (Rerr (Rabort Rtype_error),t)
    | res => res) = (r,s')) (g : Good t r) :
    bviSem.evaluate ([x],env,s) = (r,s') ∧ Single r := by
  apply checked _ g
  generalize bviSem.evaluate ([x],env,s) = a at *
  rcases a with ⟨res,u⟩
  cases res with
  | Rval => exact ev
  | Rerr e => cases e with
    | Rabort => exact ev
    | Rraise v => cases v <;> exact ev

theorem simCall (laws : Laws m α β) (ticks : Nat) (dest : Option Nat) (handler : Option bvi.exp)
    (ih : Sim m xs env s)
    (body : ∀ vs s₁ args x, bviSem.evaluate (xs,env,s) = (Rval vs,s₁) →
      bvlSem.find_code dest vs s₁.code = some (args,x) → ¬s₁.clock < ticks+1 →
      Sim m [x] args (bviSem.dec_clock (ticks+1) s₁))
    (handle : ∀ vs s₁ args x v s₂ y, bviSem.evaluate (xs,env,s) = (Rval vs,s₁) →
      bvlSem.find_code dest vs s₁.code = some (args,x) → ¬s₁.clock < ticks+1 →
      bviSem.evaluate ([x],args,bviSem.dec_clock (ticks+1) s₁) = (Rerr (Rraise (Exn v)),s₂) →
      handler = some y → Sim m [y] (v::env) s₂) :
    Sim m [.Call ticks dest xs handler] env s := by
  intro r s' t n corr tail live p js i ev a sing g hc
  rw [bviSem.evaluate] at ev
  split at ev
  · cases ev; exact (g.1 rfl).elim
  rw [bviSem.fix_clock_evaluate] at ev
  obtain ⟨c,ks,k,hk⟩ := compiled n corr False live xs
  cases he : bviSem.evaluate (xs,env,s) with
  | mk res s₁ =>
    rw [he] at ev
    cases res with
    | Rerr e =>
      cases ev
      have bad := ih he a (by simp) g hk
      cases handler with
      | none => rw [compile,hk] at hc; cases hc; exact bad.err
      | some y =>
        obtain ⟨q,b,l,hl⟩ := compiledOne (k+1) (k::corr) False live y
        rw [compile,hk] at hc
        simp only [hl] at hc; cases hc; exact bad.err
    | Rval vs =>
      obtain ⟨u,h,f,fr,c⟩ := (ih he a (by simp) val_good hk).normal
      obtain ⟨zs,hz,rfl⟩ := c.get
      have ini := fr.next a h
      have gd := g.next fr.same
      cases hf : bvlSem.find_code dest (zs.map m.val) s₁.code with
      | none => simp only [hf] at ev; cases ev; exact (g.1 rfl).elim
      | some pair =>
        obtain ⟨args,x⟩ := pair
        obtain ⟨args',ss,rfl,hfind⟩ := laws.find _ _ _ _ _ _ ⟨h,hf⟩
        simp only [hf] at ev
        have step (r₁ : BR) (s₂ : B α β) (ok : ¬s₁.clock < ticks+1)
            (e : bviSem.evaluate ([x],args'.map m.val,bviSem.dec_clock (ticks+1) s₁) = (r₁,s₂)) :
            Enter m (bviSem.dec_clock ticks s₁) args' x r₁ s₂ := by
          right
          refine ⟨by simp [bviSem.dec_clock]; omega,?_⟩
          rw [clockDec]
          exact callee laws (body _ _ _ _ he hf ok) e
        cases handler with
        | none =>
          rw [compile,hk] at hc; cases hc
          refine Run.pre ?_ f fr
          split at ev
          next low =>
            cases ev
            by_cases lt : s₁.clock < ticks
            · exact runTimeout h lt
            refine Run.ticks (by rw [← h.1]; omega) ?_
            exact noHandler (ini.dec ticks) hz hfind (enter_zero (by omega)) gd (by simp [Single])
          next ok =>
            refine Run.ticks (by rw [← h.1]; omega) ?_
            rw [bviSem.fix_clock_evaluate] at ev
            simp only [↓reduceIte] at ev
            obtain ⟨e,valid⟩ := checkedPlain (x := x) (env := args'.map m.val)
              (s := bviSem.dec_clock (ticks+1) s₁) ev gd
            exact noHandler (ini.dec ticks) hz hfind (step _ _ ok e) gd valid
        | some y =>
          obtain ⟨q,b,l,hl⟩ := compiledOne (k+1) (k::corr) False live y
          rw [compile,hk] at hc
          simp only [hl,HD] at hc; cases hc
          refine Run.pre ?_ f fr
          split at ev
          next low =>
            cases ev
            by_cases lt : s₁.clock < ticks
            · exact runTimeout h lt
            refine Run.ticks (by rw [← h.1]; omega) ?_
            exact withHandler (ini.dec ticks) hz hfind (enter_zero (by omega))
              (by simp) hl (by simp) rfl gd
          next ok =>
            refine Run.ticks (by rw [← h.1]; omega) ?_
            cases ec : bviSem.evaluate ([x],args'.map m.val,bviSem.dec_clock (ticks+1) s₁) with
            | mk r₁ s₂ =>
              have len (vs) (e : r₁ = Rval vs) : vs.length = 1 := by
                subst r₁; exact (bviProps.evaluate_IMP_LENGTH _ _ _ _ _ ec).symm
              refine withHandler (ini.dec ticks) hz hfind (step _ _ ok ec) len hl ?_ ?_ gd
              · intro v hr
                exact handle _ _ _ _ _ _ _ he hf ok (by rw [ec,hr]) rfl
              · rw [bviSem.fix_clock_evaluate,ec] at ev
                cases r₁ with
                | Rval => exact ev
                | Rerr e => cases e with
                  | Rabort => exact ev
                  | Rraise v => cases v with
                    | Ret => exact ev
                    | Exn => simpa only [handleB,checkRet,THE,reduceCtorEq,↓reduceIte] using ev

end Aux.M17PartW
