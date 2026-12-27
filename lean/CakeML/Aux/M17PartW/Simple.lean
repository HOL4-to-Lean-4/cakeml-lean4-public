import CakeML.Aux.M17PartW.Spec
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

theorem compiled (n : Nat) (corr : Names) (tail : Prop) (live : Names) (xs : List bvi.exp) :
    ∃ c ks k, compile n corr tail live xs = (c,ks,k) := by
  exact ⟨_,_,_,rfl⟩

theorem compiledOne (n : Nat) (corr : Names) (tail : Prop) (live : Names) (x : bvi.exp) :
    ∃ c b k, compile n corr tail live [x] = (c,[b],k) := by
  obtain ⟨c,ks,k,hk⟩ := compiled n corr tail live [x]
  obtain ⟨b,rfl⟩ := compile_SING_IMP _ _ _ _ _ _ _ _ hk
  exact ⟨_,_,_,hk⟩

theorem readOne (h : Corr m t.locals [i] vs) :
    ∃ v, dataSem.get_var i t.locals = some v ∧ vs = [m.val v] := by
  cases vs with
  | nil => exact False.elim h
  | cons x xs =>
    obtain ⟨e,f⟩ := corr_cons.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp e
    cases xs with
    | nil => exact ⟨v,hv,rfl⟩
    | cons => exact False.elim f

theorem simNil : Sim m [] env s := by
  intro r s' t n corr tail live p js i ev a sing g hc
  rw [bviSem.evaluate] at ev
  rw [compile] at hc
  cases ev; cases hc
  exact Run.val a.rel (sing (by simp)) (by rw [dataSem.evaluate]) (.refl a.bound) .nil

theorem simVar (l : Nat) : Sim m [.Var l] env s := by
  intro r s' t n corr tail live p js i ev a sing g hc
  rw [bviSem.evaluate] at ev
  split at ev
  next hl =>
    cases ev
    obtain ⟨v,hv,hx⟩ := a.vars.index hl
    rw [compile] at hc
    by_cases ht : tail
    · simp only [if_pos ht] at hc
      cases hc
      exact Run.done (d := Rval [v]) (a.rel.flush False)
        (by rw [dataSem.evaluate]; simp [dataSem.get_vars,dataSem.get_var,hv])
        (by rw [← hx]; exact .value [v] ht (by simp [Same,dataSem.flush_state]))
    · simp only [if_neg ht] at hc
      cases hc
      exact Run.val a.rel ht (by rw [dataSem.evaluate]) (.refl (a.bound.mono (by unfold MAX; split <;> omega)))
        (corr_cons.mpr ⟨by rw [hv,Option.map_some,hx],.nil⟩)
  · cases ev; exact (g.1 rfl).elim

theorem simTick (ih : s.clock ≠ 0 → Sim m [x] env (bviSem.dec_clock 1 s)) :
    Sim m [.Tick x] env s := by
  intro r s' t n corr tail live p js i ev a sing g hc
  obtain ⟨c,ks,k,hk⟩ := compiled n corr tail live [x]
  rw [compile,hk] at hc; cases hc
  rw [bviSem.evaluate] at ev
  split at ev
  next hz =>
    cases ev
    have ht := a.rel.1.symm.trans hz
    exact Run.done (a.rel.flush True)
      (by rw [seq_eval,dataSem.evaluate]; simp [ht]) (.abort _)
  next hz =>
    have ht : t.clock ≠ 0 := a.rel.1 ▸ hz
    have b : Init m (bviSem.dec_clock 1 s) (dataSem.dec_clock t) n env corr live :=
      ⟨a.rel.dec 1,a.bound,a.vars,a.has⟩
    exact (ih hz ev b sing g hk).pre (by rw [dataSem.evaluate,if_neg ht]) (n := n)
      ⟨⟨rfl,rfl⟩,fun _ _ => rfl,a.bound⟩

theorem simReturn (ih : Sim m xs env s) : Sim m [.Return xs] env s := by
  intro r s' t n corr tail live p js i ev a sing g hc
  obtain ⟨c,ks,k,hk⟩ := compiled n corr False live xs
  rw [compile,hk] at hc; cases hc
  rw [bviSem.evaluate] at ev
  cases he : bviSem.evaluate (xs,env,s) with
  | mk res s₁ =>
    rw [he] at ev
    cases res with
    | Rerr e =>
      cases ev
      exact (ih he a (by simp) g hk).err
    | Rval vs =>
      cases ev
      obtain ⟨u,h,f,b,corr'⟩ := (ih he a (by simp) val_good hk).normal
      obtain ⟨zs,hz,rfl⟩ := corr'.get
      exact Run.done (h.flush False)
        (by rw [seq_eval,f]; simp only [↓reduceIte]; rw [dataSem.evaluate,hz])
        (.ret zs (b.same.trans (by simp [Same,dataSem.flush_state])))

theorem simRaise (ih : Sim m [x] env s) : Sim m [.Raise x] env s := by
  intro r s' t n corr tail live p js i ev a sing g hc
  obtain ⟨c,b,k,hk⟩ := compiledOne n corr False live x
  rw [compile,hk] at hc; cases hc
  rw [bviSem.evaluate] at ev
  cases he : bviSem.evaluate ([x],env,s) with
  | mk res s₁ =>
    rw [he] at ev
    cases res with
    | Rerr e =>
      cases ev
      exact (ih he a (by simp) g hk).err
    | Rval vs =>
      cases ev
      obtain ⟨u,h,f,fr,corr'⟩ := (ih he a (by simp) val_good hk).normal
      obtain ⟨v,hv,rfl⟩ := readOne corr'
      obtain ⟨w,hw,hr,hj⟩ := h.pop (fr.same.ready (g.2 ⟨_,rfl⟩))
      exact Run.done hr
        (by rw [seq_eval,f]; simp only [↓reduceIte,HD]; rw [dataSem.evaluate,hv]; simp [hw])
        (.exn v (fr.same.jump hj))

theorem simLet (ih : Sim m xs env s)
    (body : ∀ vs s₁, bviSem.evaluate (xs,env,s) = (Rval vs,s₁) → Sim m [x] (vs ++ env) s₁) :
    Sim m [.Let xs x] env s := by
  intro r s' t n corr tail live p js i ev a sing g hc
  obtain ⟨c,ks,k,hk⟩ := compiled n corr False live xs
  obtain ⟨q,ls,l,hl⟩ := compiled k (ks ++ corr) tail live [x]
  rw [compile,hk] at hc
  simp only [hl] at hc; cases hc
  rw [bviSem.evaluate,bviSem.fix_clock_evaluate] at ev
  cases he : bviSem.evaluate (xs,env,s) with
  | mk res s₁ =>
    rw [he] at ev
    cases res with
    | Rerr e =>
      cases ev
      exact (ih he a (by simp) g hk).err
    | Rval vs =>
      obtain ⟨u,h,f,fr,corr'⟩ := (ih he a (by simp) val_good hk).normal
      have b := fr.next a h
      have ini : Init m s₁ u k (vs ++ env) (ks ++ corr) live :=
        ⟨h,fr.bound,corr'.append b.vars,b.has⟩
      have run := body vs s₁ he ev ini sing (g.next fr.same) hl
      exact (run.sub (by simp; grind)).pre f fr

theorem simCons (ih : Sim m [x] env s)
    (rest : ∀ vs s₁, bviSem.evaluate ([x],env,s) = (Rval vs,s₁) → Sim m (y::xs) env s₁) :
    Sim m (x::y::xs) env s := by
  intro r s' t n corr tail live p js i ev a sing g hc
  have nt := sing (by simp)
  have eq : tail = False := propext (iff_false_intro nt)
  subst tail
  obtain ⟨c,b,k,hk⟩ := compiledOne n corr False live x
  obtain ⟨q,ls,l,hl⟩ := compiled k corr False (b::live) (y::xs)
  rw [compile,hk] at hc
  simp only [HD,hl] at hc; cases hc
  rw [bviSem.evaluate,bviSem.fix_clock_evaluate] at ev
  cases he : bviSem.evaluate ([x],env,s) with
  | mk res s₁ =>
    rw [he] at ev
    cases res with
    | Rerr e =>
      cases ev
      exact (ih he a (by simp) g hk).err
    | Rval vs =>
      obtain ⟨u,h,f,fr,corr'⟩ := (ih he a (by simp) val_good hk).normal
      obtain ⟨v,hv,rfl⟩ := readOne corr'
      have z := fr.next a h
      have ini : Init m s₁ u k env corr (b::live) := by
        refine { z with has := ?_ }
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact corr'.has _ (by simp)
        exact z.has j hj
      cases he' : bviSem.evaluate (y::xs,env,s₁) with
      | mk res s₂ =>
        simp only [he'] at ev
        cases res with
        | Rerr e =>
          cases ev
          obtain ⟨w,d,hr,fw,done⟩ :=
            (rest _ _ he he' ini (by simp) (g.next fr.same) hl).stop (by simp)
          exact Run.done hr (by simp [seq_eval,f,fw]) (done.prev fr.same)
        | Rval ys =>
          cases ev
          obtain ⟨w,hr,fw,fr',c'⟩ := (rest _ _ he he' ini (by simp) val_good hl).normal
          apply Run.val hr nt (by simp [seq_eval,f,fw]) (fr.trans (fr'.sub (by simp; grind)))
          exact (corr'.keep (fun j hj => fr'.keep j (by simp at hj; simp [hj]))).append c'

end Aux.M17PartW
