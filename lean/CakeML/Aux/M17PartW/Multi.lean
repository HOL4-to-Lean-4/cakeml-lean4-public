import CakeML.Aux.M17PartW.Call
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
variable {args zs : List V} {ss : Option Nat} {dest rets ticks : Nat} {s₁ : B α β} {r₁ : BR}

def continueB (rets : Nat) (y : bvi.exp) (env : List W) (r : BR) (s : B α β) :=
  match r with
  | .Rval _ => (Rerr (Rabort Rtype_error),s)
  | .Rerr (.Rraise (.Ret vs)) =>
    if vs.length = rets then bviSem.evaluate ([y],vs ++ env,s) else (Rerr (Rabort Rtype_error),s)
  | _ => (r,s)

theorem contGood (ev : continueB rets y env r₁ s₁ = (r,s')) (g : Good t r) : Good t r₁ := by
  constructor
  · intro e; subst r₁; cases ev; exact g.1 rfl
  · rintro ⟨v,rfl⟩; cases ev; exact g.2 ⟨_,rfl⟩

theorem directReturn (laws : Laws m α β) (a : Init m s t n env corr live)
    (hv : dataSem.get_vars js t.locals = some zs)
    (hf : dataSem.find_code (some dest) zs t.code t.stack_frame_sizes = some (args,compile_exp args.length x,ss))
    (body : Enter m s args x r₁ s₁)
    (ev : continueB rets (.Return (GENLIST bvi.Var rets)) env r₁ s₁ = (r,s')) (g : Good t r) :
    Run m tail t (live ++ corr) r s' (.Call none (some dest) js none) [n] (n+1) := by
  have target := targetTail a.rel hv hf
  rcases body with ⟨hz,rfl,rfl⟩|⟨hz,body⟩
  · cases ev
    obtain ⟨u,h,f⟩ := target.1 (a.rel.1.symm.trans hz)
    exact Run.done h f (.abort _)
  have h : ∀ vs, r₁ = Rval vs → tail := by
    rintro vs rfl; cases ev; exact (g.1 rfl).elim
  have run := tailRun (ks := live ++ corr) (js := [n]) (i := n+1)
    target a.rel (a.rel.1 ▸ hz) body (contGood ev g) h
  cases r₁ with
  | Rval => cases ev; exact (g.1 rfl).elim
  | Rerr e => cases e with
    | Rabort => cases ev; exact run
    | Rraise v => cases v with
      | Exn => cases ev; exact run
      | Ret vs =>
        rw [continueB] at ev
        split at ev
        next he => rw [laws.rets _ _ _ _ he] at ev; cases ev; exact run
        · cases ev; exact (g.1 rfl).elim

theorem multiReturn (a : Init m s t n env corr live)
    (hv : dataSem.get_vars js t.locals = some zs)
    (hf : dataSem.find_code (some dest) zs t.code t.stack_frame_sizes = some (args,compile_exp args.length x,ss))
    (body : Enter m s args x r₁ s₁)
    (ev : continueB rets y env r₁ s₁ = (r,s')) (g : Good t r)
    (ih : ∀ vs, r₁ = Rerr (Rraise (Ret vs)) → vs.length = rets → Sim m [y] (vs ++ env) s₁)
    (hc : compile (n+rets) (GENLIST (fun i => n+i) rets ++ corr) tail live [y] = (q,ks,i)) :
    Run m tail t (live ++ corr) r s'
      (.Seq (.Call (some (GENLIST (fun i => n+i) rets,sptree.list_to_num_set (live ++ corr)))
        (some dest) js none) q) ks i := by
  obtain ⟨l,hl,hb,hk⟩ := cut a.bound a.all
  obtain ⟨hd,len,rng⟩ := slots n rets
  have target := targetSave a.rel hv hf hl hd none
  rcases body with ⟨hz,rfl,rfl⟩|⟨hz,body⟩
  · cases ev
    obtain ⟨u,h,f⟩ := target.1 (a.rel.1.symm.trans hz)
    exact Run.done h (by simp [seq_eval,f,timeoutD]) (.abort _)
  have gd := contGood ev g
  have after := savedRun target a.rel a.all hb hk hd (Nat.le_add_right _ _) rng
    (a.rel.1 ▸ hz) body gd.1 (fun e _ => gd.2 e)
  cases r₁ with
  | Rval => cases ev; exact (g.1 rfl).elim
  | Rerr e => cases e with
    | Rabort => cases ev; simp only [After] at after; exact after.err
    | Rraise v => cases v with
      | Exn => cases ev; simp only [After] at after; exact after.err
      | Ret vs =>
        rw [continueB] at ev
        split at ev
        next he =>
          obtain ⟨u,h,f,fr,c⟩ := (after (he.trans len.symm)).normal
          have b := fr.next a h
          have run := ih vs rfl he ev ⟨h,fr.bound,c.append b.vars,b.has⟩ (by simp) (g.next fr.same) hc
          exact (run.sub (by simp; grind)).pre f fr
        · cases ev; exact (g.1 rfl).elim

theorem tickSeq (t : D α β) (ticks : Nat) (p q : dataLang.prog) :
    dataSem.evaluate (.Seq (dataLang.mk_ticks ticks p) q,t) =
      dataSem.evaluate (dataLang.mk_ticks ticks (.Seq p q),t) := by
  rw [seq_eval,dataProps.evaluate_mk_ticks,dataProps.evaluate_mk_ticks]
  split
  · simp
  · rw [seq_eval]

theorem assoc (t : D α β) (p q c : dataLang.prog) :
    dataSem.evaluate (.Seq (.Seq p q) c,t) = dataSem.evaluate (.Seq p (.Seq q c),t) := by
  simp only [seq_eval]
  split <;> simp [*]

theorem simLetCall (laws : Laws m α β) (rets ticks dest : Nat) (ih : Sim m xs env s)
    (body : ∀ vs s₁ args x, bviSem.evaluate (xs,env,s) = (Rval vs,s₁) →
      bvlSem.find_code (some dest) vs s₁.code = some (args,x) → ¬s₁.clock < ticks+1 →
      Sim m [x] args (bviSem.dec_clock (ticks+1) s₁))
    (cont : ∀ vs s₁ args x ws s₂, bviSem.evaluate (xs,env,s) = (Rval vs,s₁) →
      bvlSem.find_code (some dest) vs s₁.code = some (args,x) → ¬s₁.clock < ticks+1 →
      bviSem.evaluate ([x],args,bviSem.dec_clock (ticks+1) s₁) = (Rerr (Rraise (Ret ws)),s₂) →
      ws.length = rets → Sim m [y] (ws ++ env) s₂) :
    Sim m [.LetCall rets ticks dest xs y] env s := by
  intro r s' t n corr tail live p js i ev a sing g hc
  obtain ⟨c,ks,k,hk⟩ := compiled n corr False live xs
  obtain ⟨q,ls,l,hl⟩ := compiled (k+rets) (GENLIST (fun i => k+i) rets ++ corr) tail live [y]
  rw [compile,hk] at hc
  simp only [hl] at hc
  rw [bviSem.evaluate,bviSem.fix_clock_evaluate] at ev
  cases he : bviSem.evaluate (xs,env,s) with
  | mk res s₁ =>
    rw [he] at ev
    cases res with
    | Rerr e =>
      cases ev
      have bad := ih he a (by simp) g hk
      split at hc
      · cases hc; exact bad.err
      · cases hc; exact (Run.err (corr := []) (j := 0) (tail' := False) bad).err
    | Rval vs =>
      obtain ⟨u,h,f,fr,c⟩ := (ih he a (by simp) val_good hk).normal
      obtain ⟨zs,hz,rfl⟩ := c.get
      have ini := fr.next a h
      have gd := g.next fr.same
      cases hf : bvlSem.find_code (some dest) (zs.map m.val) s₁.code with
      | none => simp only [hf] at ev; cases ev; exact (g.1 rfl).elim
      | some pair =>
        obtain ⟨args,x⟩ := pair
        obtain ⟨args',ss,rfl,hfind⟩ := laws.find _ _ _ _ _ _ ⟨h,hf⟩
        simp only [hf] at ev
        by_cases lt : s₁.clock < ticks
        · rw [dif_pos (show s₁.clock < ticks+1 by omega)] at ev
          cases ev
          split at hc
          · cases hc; exact (runTimeout h lt).pre f fr
          · cases hc; exact ((runTimeout (js := []) (i := 0) (tail := False) h lt).pre f fr).err
        have step : ∃ r₁ s₂, Enter m (bviSem.dec_clock ticks s₁) args' x r₁ s₂ ∧
            continueB rets y env r₁ s₂ = (r,s') ∧
            ∀ ws, r₁ = Rerr (Rraise (Ret ws)) → ws.length = rets → Sim m [y] (ws ++ env) s₂ := by
          split at ev
          next low =>
            cases ev
            exact ⟨_,_,enter_zero (by omega),rfl,by simp⟩
          next ok =>
            rw [bviSem.fix_clock_evaluate] at ev
            cases ec : bviSem.evaluate ([x],args'.map m.val,bviSem.dec_clock (ticks+1) s₁) with
            | mk r₁ s₂ =>
              refine ⟨r₁,s₂,.inr ⟨by simp [bviSem.dec_clock]; omega,?_⟩,?_,?_⟩
              · rw [clockDec]; exact callee laws (body _ _ _ _ he hf ok) ec
              · rw [ec] at ev
                cases r₁ with
                | Rval => exact ev
                | Rerr e => cases e with
                  | Rabort => exact ev
                  | Rraise v => cases v <;> exact ev
              · intro ws hw
                exact cont _ _ _ _ _ _ he hf ok (by rw [ec,hw])
        obtain ⟨r₁,s₂,enter,hc',next⟩ := step
        have le : ticks ≤ u.clock := by rw [← h.1]; omega
        split at hc
        next eq =>
          subst y; cases hc
          exact ((directReturn laws (ini.dec ticks) hz hfind enter hc' gd).ticks le).pre f fr
        · cases hc
          have run := multiReturn (ini.dec ticks) hz hfind enter hc' gd next hl
          exact (((run.ticks le).congr (tickSeq _ _ _ _)).pre f fr).congr (assoc _ _ _ _)

end Aux.M17PartW
