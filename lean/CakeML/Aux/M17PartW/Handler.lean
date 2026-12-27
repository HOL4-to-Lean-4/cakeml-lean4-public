import CakeML.Aux.M17PartW.Force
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
variable {args zs : List V} {ss : Option Nat} {dest : Option Nat}

theorem noHandler (h : Init m s t n env corr live)
    (hv : dataSem.get_vars js t.locals = some zs)
    (hf : dataSem.find_code dest zs t.code t.stack_frame_sizes = some (args,compile_exp args.length x,ss))
    (body : Enter m s args x r s') (g : Good t r) (ok : Single r) :
    Run m tail t (live ++ corr) r s'
      (.Call (if tail then none else some ([n],sptree.list_to_num_set (live ++ corr))) dest js none)
      [n] (n+1) := by
  refine normalCall (ss := ss) h.rel h.all h.bound (Nat.le_refl _) body g ok ?_ ?_
  · intro b; rw [if_pos b]; exact targetTail h.rel hv hf
  · intro b l hc; rw [if_neg b]; exact targetSave h.rel hv hf hc (by simp [ALL_DISTINCT]) _

theorem handleRun {v : V} {k : Nat} (a : Init m s t n env corr live) (h : Rel m s' u)
    (fr : Frame t u (live ++ corr) n)
    (he : dataSem.evaluate (p,t) = dataSem.evaluate (.Seq q (.Move i k),dataSem.set_var n v u))
    (hc : compile (n+1) (n::corr) False live [y] = (q,[k],i))
    (ih : Sim m [y] (m.val v::env) s') {s₂ : B α β}
    (ev : checkRet (bviSem.evaluate ([y],m.val v::env,s')) = (r,s₂)) (g : Good t r) :
    Run m False t (live ++ corr) r s₂ p [i] (i+1) := by
  obtain ⟨f,_⟩ := checked ev g
  have fw := fr.write a.all v
  have ini := fw.next a (show Rel m s' (dataSem.set_var n v u) from h)
  have ext : Init m s' (dataSem.set_var n v u) (n+1) (m.val v::env) (n::corr) live :=
    ⟨h,fw.bound,(written _ _ _).append ini.vars,ini.has⟩
  have run := (ih f ext (by simp) (g.next fw.same) hc).move ext.all (Nat.le_refl _)
  have sub : ∀ k ∈ live ++ corr, k ∈ live ++ n::corr := by simp; grind
  obtain ⟨w,hr,⟨ys,rfl,nt,ew,b,c⟩|⟨d,ew,done⟩⟩ := run.sub sub
  · exact Run.val hr nt (he.trans ew) (fw.trans b) c
  exact Run.done hr (he.trans ew) (done.prev fw.same)

def handleB (y : bvi.exp) (env : List W) (r : BR) (s : B α β) :=
  match r with
  | .Rerr (.Rraise (.Exn v)) => checkRet (bviSem.evaluate ([y],v::env,s))
  | .Rerr (.Rraise (.Ret _)) => (Rerr (Rabort Rtype_error),s)
  | _ => (r,s)

theorem withHandler {k : Nat} {r₁ : BR} {s₁ : B α β}
    (a : Init m s t n env corr live) (hv : dataSem.get_vars js t.locals = some zs)
    (hf : dataSem.find_code dest zs t.code t.stack_frame_sizes = some (args,compile_exp args.length x,ss))
    (body : Enter m s args x r₁ s₁) (len : ∀ vs, r₁ = Rval vs → vs.length = 1)
    (hc : compile (n+1) (n::corr) False live [y] = (q,[k],i))
    (ih : ∀ v, r₁ = Rerr (Rraise (Exn v)) → Sim m [y] (v::env) s₁)
    (ev : handleB y env r₁ s₁ = (r,s')) (g : Good t r) :
    Run m tail t (live ++ corr) r s'
      (.Seq (.Call (some ([i],sptree.list_to_num_set (live ++ corr))) dest js
        (some (n,.Seq q (.Move i k)))) (if tail then .Return [i] else .Skip)) [i] (i+1) := by
  apply Run.finish
  have le := compile_LESS_EQ _ _ _ _ _ _ _ _ hc
  obtain ⟨l,hl,hb,hk⟩ := cut a.bound a.all
  have hd : ALL_DISTINCT [i] := by simp [ALL_DISTINCT]
  have target := targetSave a.rel hv hf hl hd (some (n,.Seq q (.Move i k)))
  rcases body with ⟨hz,rfl,rfl⟩|⟨hz,body⟩
  · cases ev
    obtain ⟨u,hr,e⟩ := target.1 (a.rel.1.symm.trans hz)
    exact Run.done hr e (.abort _)
  have gt : r₁ ≠ Rerr (Rabort Rtype_error) := by
    intro h; subst r₁; cases ev; exact g.1 rfl
  have after := savedRun (i := i+1) target a.rel a.all hb hk hd (by omega)
    (by simp; omega) (a.rel.1 ▸ hz) body gt (by simp)
  cases r₁ with
  | Rval vs => cases ev; exact after (len vs rfl)
  | Rerr e => cases e with
    | Rabort => cases ev; exact after
    | Rraise v => cases v with
      | Ret => cases ev; exact (g.1 rfl).elim
      | Exn v =>
        obtain ⟨u,z,h,fr,rfl,f⟩ := after
        exact handleRun a h fr f hc (ih _ rfl) ev g

end Aux.M17PartW
