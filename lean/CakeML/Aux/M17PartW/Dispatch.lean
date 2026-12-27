import CakeML.Aux.M17PartW.Invoke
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
open dataSem (evaluate dec_clock push_env)
variable {args : List V} {ss : Option Nat} {handler : Handler} {l : Loc}

def After (m : Model) (t : D α β) (ks : Names) (s : B α β) (p : dataLang.prog)
    (js : Names) (i n : Nat) (handler : Handler) (r : BR) : Prop :=
  match r with
  | .Rval vs | .Rerr (.Rraise (.Ret vs)) =>
    vs.length = js.length → Run m False t ks (Rval vs) s p js i
  | .Rerr (.Rraise (.Exn v)) =>
    match handler with
    | none => Run m False t ks (Rerr (Rraise (Exn v))) s p js i
    | some (k,h) => ∃ u x, Rel m s u ∧ Frame t u ks n ∧ v = m.val x ∧
        evaluate (p,t) = evaluate (h,dataSem.set_var k x u)
  | .Rerr (.Rabort a) => Run m False t ks (Rerr (Rabort a)) s p js i

theorem savedValue {zs : List V} {b : Prop}
    (ha : Has t.locals ks) (bd : Bound l n) (a : Keep t.locals l ks)
    (dist : ALL_DISTINCT js) (le : n ≤ i) (rng : ∀ k ∈ js, n ≤ k ∧ k < i)
    (hr : Rel m s u) (hs : Same (push_env l b (dec_clock t)) u)
    (e : evaluate (p,t) = response js handler (Rval zs) u)
    (len : (zs.map m.val).length = js.length) :
    Run m False t ks (Rval (zs.map m.val)) s p js i := by
  rw [List.length_map] at len
  obtain ⟨w,hw,h,fr⟩ := popFrame hs hr bd a
  obtain ⟨f,c⟩ := writeMany fr ha dist len le rng
  exact Run.val (u := dataSem.set_vars js zs w) h (by simp) (by simpa [response,hw,len] using e) f c

theorem savedRun (target : SavedCall m s t p args x ss l js handler)
    (h : Rel m s t) (ha : Has t.locals ks) (bd : Bound l n) (a : Keep t.locals l ks)
    (dist : ALL_DISTINCT js) (le : n ≤ i) (rng : ∀ k ∈ js, n ≤ k ∧ k < i)
    (hz : t.clock ≠ 0)
    (body : Callee m args x (bviSem.dec_clock 1 s) r s')
    (g : r ≠ Rerr (Rabort Rtype_error))
    (ready : (∃ v, r = Rerr (Rraise (Exn v))) → handler = none → Ready t) :
    After m t ks s' p js i n handler r := by
  have gd : Good (push_env l (IS_SOME handler) (dec_clock t)) r :=
    pushGood g (fun e b => ready e (by cases handler <;> simp_all only [IS_SOME, not_true_eq_false]))
  have rel : Rel m (bviSem.dec_clock 1 s) (push_env l (IS_SOME handler) (dec_clock t)) := by
    unfold push_env; split <;> exact h.dec 1
  obtain ⟨u,d,hr,ev,done⟩ := body ss rel gd
  have f := target.2 hz _ _ ev
  cases done with
  | value zs _ hs => exact savedValue ha bd a dist le rng hr hs f
  | ret zs hs => exact savedValue ha bd a dist le rng hr hs f
  | abort e => exact Run.done hr f (.abort e)
  | exn v hj =>
    cases handler with
    | some hd =>
      obtain ⟨k,hp⟩ := hd
      exact ⟨u,v,hr,handlerFrame hj bd a,rfl,f⟩
    | none =>
      have ht := ready ⟨_,rfl⟩ rfl
      obtain ⟨sz,hj⟩ := hj
      rw [IS_SOME,uncaught _ (dec_clock t) ht] at hj
      exact Run.done hr f (.exn v ⟨sz,hj⟩)

theorem tailRun (target : TailCall m s t p args x ss) (h : Rel m s t)
    (hz : t.clock ≠ 0) (body : Callee m args x (bviSem.dec_clock 1 s) r s')
    (g : Good t r) (ht : ∀ vs, r = Rval vs → tail) :
    Run m tail t ks r s' p js i := by
  obtain ⟨u,d,hr,ev,done⟩ := body (t := dec_clock t) ss (h.dec 1) g
  refine Run.done hr (target.2 hz _ _ ev) ?_
  cases done with
  | value zs _ hs => exact .value zs (ht _ rfl) hs
  | ret zs hs => exact .ret zs hs
  | abort e => exact .abort e
  | exn v hj => exact .exn v hj

def Single (r : BR) := (∀ vs, r = Rval vs → vs.length = 1) ∧
  ∀ vs, r ≠ Rerr (Rraise (Ret vs))

theorem afterSingle (h : After m t ks s p [i] j n none r) (ok : Single r) :
    Run m False t ks r s p [i] j := by
  cases r with
  | Rval vs => exact h (ok.1 vs rfl)
  | Rerr e => cases e with
    | Rabort => exact h
    | Rraise v => cases v with
      | Exn => exact h
      | Ret vs => exact (ok.2 vs rfl).elim

def Enter (m : Model) (s : B α β) (args : List V) (x : bvi.exp) (r : BR) (s' : B α β) :=
  (s.clock = 0 ∧ r = timeoutB ∧ s' = s) ∨
  (s.clock ≠ 0 ∧ Callee m args x (bviSem.dec_clock 1 s) r s')

theorem normalCall (h : Rel m s t) (ha : Has t.locals ks) (bd : Bound t.locals n)
    (le : n+1 ≤ i) (body : Enter m s args x r s') (g : Good t r) (ok : Single r)
    (ht : tail → TailCall m s t p args x ss)
    (hs : ¬tail → ∀ l, dataSem.cut_env (sptree.list_to_num_set ks) t.locals = some l →
      SavedCall m s t p args x ss l [n] none) :
    Run m tail t ks r s' p [n] i := by
  by_cases a : tail
  · rcases body with ⟨hz,rfl,rfl⟩|⟨hz,b⟩
    · obtain ⟨u,hr,e⟩ := (ht a).1 (h.1.symm.trans hz)
      exact Run.done hr e (.abort _)
    exact tailRun (ht a) h (h.1 ▸ hz) b g (fun _ _ => a)
  have et := propext (iff_false_intro a)
  subst tail
  obtain ⟨l,hc,hb,hk⟩ := cut bd ha
  have tgt := hs a l hc
  rcases body with ⟨hz,rfl,rfl⟩|⟨hz,b⟩
  · obtain ⟨u,hr,e⟩ := tgt.1 (h.1.symm.trans hz)
    exact Run.done hr e (.abort _)
  exact afterSingle (savedRun tgt h ha hb hk (by simp [ALL_DISTINCT]) (by omega)
    (by simp; omega) (h.1 ▸ hz) b g.1 (fun e _ => g.2 e)) ok

theorem runTimeout (h : Rel m s t) (hz : s.clock < n) :
    Run m tail t ks timeoutB {s with clock := 0} (dataLang.mk_ticks n p) js i := by
  have ht : t.clock < n := h.1 ▸ hz
  refine Run.done (d := timeoutD)
    (u := {t with locals := sptree.fromList [], locals_size := some 0, stack := [], clock := 0})
    ⟨rfl,h.2⟩ ?_ (.abort _)
  rw [dataProps.evaluate_mk_ticks,if_pos ht]

theorem clockDec (s : B α β) (n : Nat) :
    bviSem.dec_clock 1 (bviSem.dec_clock n s) = bviSem.dec_clock (n+1) s := by
  simp [bviSem.dec_clock,Nat.sub_sub]

end Aux.M17PartW
