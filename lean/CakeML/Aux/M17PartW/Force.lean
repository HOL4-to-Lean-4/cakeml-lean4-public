import CakeML.Aux.M17PartW.Dispatch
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

def checkRet (a : BR × B α β) :=
  match a with
  | (.Rerr (.Rraise (.Ret _)),s) => (Rerr (Rabort Rtype_error),s)
  | a => a

theorem checked (h : checkRet (bviSem.evaluate ([x],env,s)) = (r,s')) (g : Good t r) :
    bviSem.evaluate ([x],env,s) = (r,s') ∧ Single r := by
  have e : bviSem.evaluate ([x],env,s) = (r,s') ∧ ∀ vs, r ≠ Rerr (Rraise (Ret vs)) := by
    unfold checkRet at h
    split at h
    · cases h; exact (g.1 rfl).elim
    next a ha =>
      exact ⟨h, fun vs hv => ha vs s' (by rw [h,hv])⟩
  refine ⟨e.1,fun vs hv => ?_,e.2⟩
  subst r
  exact (bviProps.evaluate_IMP_LENGTH _ _ _ _ _ e.1).symm

theorem forceReady {loc src : Nat} {v th : V}
    (a : Init m s t n env corr live) (hv : dataSem.get_var src t.locals = some th)
    (ht : dataSem.dest_thunk th t.refs = .IsThunk .Evaluated v) (le : n+1 ≤ i) :
    Run m tail t (live ++ corr) (Rval [m.val v]) s
      (.Force (if tail then none else some (n,sptree.list_to_num_set (live ++ corr))) loc src) [n] i := by
  by_cases b : tail
  · rw [if_pos b]
    exact Run.done (a.rel.flush False) (by rw [dataSem.evaluate,hv]; simp only [ht])
      (.value [v] b (by simp [Same,dataSem.flush_state]))
  · obtain ⟨l,hc,hb,hk⟩ := cut a.bound a.all
    have f : Frame t {t with locals := l} (live ++ corr) n := ⟨⟨rfl,rfl⟩,hk,hb⟩
    have f' := f.write a.all v
    rw [if_neg b]
    exact Run.val (u := dataSem.set_var n v {t with locals := l}) a.rel b
      (by rw [dataSem.evaluate,hv]; simp only [ht,hc]) {f' with bound := f'.bound.mono le}
      (written _ _ _)

theorem simForce (laws : Laws m α β) (loc idx : Nat)
    (body : ∀ v args x, idx < env.length →
      bviSem.dest_thunk (EL idx env) s.refs = .IsThunk .NotEvaluated v →
      bvlSem.find_code (some loc) [EL idx env,v] s.code = some (args,x) →
      s.clock ≠ 0 → Sim m [x] args (bviSem.dec_clock 1 s)) :
    Sim m [.Force loc idx] env s := by
  intro r s' t n corr tail live p js i ev a sing g hc
  rw [compile] at hc; cases hc
  rw [bviSem.evaluate] at ev
  split at ev
  · cases ev; exact (g.1 rfl).elim
  next hi =>
    have lt := Classical.not_not.mp hi
    obtain ⟨th,hth,hx⟩ := a.vars.index lt
    have le : n+1 ≤ MAX (n+1) (misc.any_el idx corr 0 + 1) := by unfold MAX; split <;> omega
    simp only at ev
    cases h : bviSem.dest_thunk (EL idx env) s.refs with
    | BadRef | NotThunk => rw [h] at ev; cases ev; exact (g.1 rfl).elim
    | IsThunk mode v =>
      obtain ⟨v',ht,hv⟩ := laws.thunk s t th mode v ⟨a.rel,by rw [hx,h]⟩
      rw [h] at ev
      cases mode with
      | Evaluated =>
        cases ev; rw [← hv]
        exact forceReady a hth ht le
      | NotEvaluated =>
        cases hf : bvlSem.find_code (some loc) [EL idx env,v] s.code with
        | none => simp only [hf] at ev; cases ev; exact (g.1 rfl).elim
        | some pair =>
          obtain ⟨args,x⟩ := pair
          obtain ⟨zs,ss,he,hfind⟩ := laws.find s t (some loc) [th,v'] args x
            ⟨a.rel,by simp only [List.map_cons,List.map_nil,hx,hv,hf]⟩
          subst args
          simp only [hf] at ev
          have run : Enter m s zs x r s' ∧ Single r := by
            split at ev
            next hz =>
              cases ev
              exact ⟨.inl ⟨hz,rfl,by cases s; simp_all only [B]⟩,by simp [Single]⟩
            next hz =>
              obtain ⟨f,ok⟩ := checked (x := x) (s := bviSem.dec_clock 1 s)
                (env := zs.map m.val) ev g
              exact ⟨.inr ⟨hz,callee laws (body _ _ _ lt h hf hz) f⟩,ok⟩
          refine normalCall (ss := ss) a.rel a.all a.bound le run.1 g run.2 ?_ ?_
          · intro b; rw [if_pos b]; exact forceTail a.rel hth ht hfind
          · intro b l hc; rw [if_neg b]; exact forceSave a.rel hth ht hfind hc n

end Aux.M17PartW
