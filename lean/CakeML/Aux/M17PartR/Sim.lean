import CakeML.Aux.M17PartR.Alter
noncomputable section
namespace Aux.M17PartR
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise)
open backendProps (option_le)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {α β γ : Type}

variable {m : Mode γ α β} {s u : state α γ} {t : state β γ}

abbrev Answer := Option (result (List v) v)

def Sim (m : Mode γ α β) (a : Answer × state α γ) (b : Answer × state β γ) :=
  (need m → a.2.safe_for_space) → a.1 = b.1 ∧ Rel m a.2 b.2

theorem doneSim {r : Answer} (h : Rel m s t) : Sim m (r,s) (r,t) :=
  fun _ => ⟨rfl,h⟩

theorem find_both (h : Rel m s t) (dest : Option Nat) (args : List v) :
    (find_code dest args s.code s.stack_frame_sizes = none ∧
     find_code dest args s.code t.stack_frame_sizes = none) ∨
    ∃ xs p a b, find_code dest args s.code s.stack_frame_sizes = some (xs,p,a) ∧
      find_code dest args s.code t.stack_frame_sizes = some (xs,p,b) ∧ SameSize m a b := by
  cases dest <;> simp only [find_code] <;> (repeat' split) <;>
    first | exact .inl ⟨rfl,rfl⟩ |
      exact .inr ⟨_,_,_,_,rfl,rfl,fun k => by rw [h.sz k]⟩

theorem linked_cases {A B : Type} {R : A → B → Prop} {a : Option A} {b : Option B}
    (h : Linked R a b) : (a = none ∧ b = none) ∨
      ∃ x y, a = some x ∧ b = some y ∧ R x y := by
  cases h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | pair r => exact .inr ⟨_,_,rfl,rfl,r⟩

theorem app_cases {op : closLang.op} {vs : List v} (h : Rel m s t)
    (nok : need m → op ≠ closLang.Install) :
    (∃ e, do_app op vs s = Rerr e ∧ do_app op vs t = Rerr e) ∨
    ∃ x a b, do_app op vs s = Rval (x,a) ∧ do_app op vs t = Rval (x,b) ∧ Rel m a b := by
  have r := app_related op vs h nok
  generalize do_app op vs s = a at *
  generalize do_app op vs t = b at *
  cases r with
  | err => exact .inl ⟨_,rfl,rfl⟩
  | ok _ h => exact .inr ⟨_,_,_,rfl,rfl,h⟩

theorem Rel.inst (h : Rel m s t) (op : closLang.op) :
    Rel m (install_sfs op s) (install_sfs op t) := by
  cases h with
  | compiler => exact .compiler _ _
  | limit => exact .limit _ _ _ _ _
  | sizes _ _ _ _ _ _ _ hr => exact .sizes _ _ _ _ _ _ _ hr

theorem nested {p : dataLang.prog} (a : Sim m (evaluate (p,s)) (evaluate (p,t))) :
    (need m ∧ ¬(evaluate (p,s)).2.safe_for_space) ∨
      ∃ r u w, evaluate (p,s) = (r,u) ∧ evaluate (p,t) = (r,w) ∧ Rel m u w ∧ u.clock ≤ s.clock := by
  by_cases hs : need m → (evaluate (p,s)).2.safe_for_space
  · obtain ⟨e,hr⟩ := a hs
    exact .inr ⟨_,_,_,rfl,by rw [e],hr,evaluateAux_clock _ _⟩
  · exact .inl ⟨Classical.byContradiction fun n => hs (fun h => False.elim (n h)),fun h => hs (fun _ => h)⟩

theorem safe_set {p : dataLang.prog} {i : Nat} {x : v}
    (h : (evaluate (p, set_var i x s)).2.safe_for_space) : s.safe_for_space :=
  (eval_growth p (set_var i x s)).safe h

theorem eval_sim (p : dataLang.prog) (h : Rel m s t) :
    Sim m (evaluate (p,s)) (evaluate (p,t)) := by
  induction p, s using eval_ind generalizing t with
  | step p s ih =>
    have ck : (t.clock = 0) = (s.clock = 0) := by rw [h.clk]
    have rf (x : v) : dest_thunk x t.refs = dest_thunk x s.refs := by rw [h.ref]
    have fc (d : Option Nat) (vs : List v) :
        find_code d vs t.code t.stack_frame_sizes = find_code d vs s.code t.stack_frame_sizes := by rw [h.code]
    cases p <;> rw [evaluate,evaluate] <;> (try simp only [h.loc,ck,rf,fc,evaluateAux_fix_clock])
    case Skip => exact doneSim h
    case Move => split <;> first | exact doneSim h | exact doneSim (h.set _ _)
    case Return => split <;> first | exact doneSim h | exact doneSim (h.flush _)
    case Tick => split <;> first | exact doneSim (h.flush _) | exact doneSim h.dec
    case MakeSpace => split <;> first | exact doneSim h | exact doneSim ((h.localEnv _).space _)
    case Raise =>
      split
      · exact doneSim h
      rcases linked_cases h.jump with ⟨a,b⟩ | ⟨x,y,a,b,k⟩
      · rw [a,b]; exact doneSim h
      · rw [a,b]; exact doneSim k
    case Assign dest op args names =>
      split
      · exact doneSim h
      split
      · exact doneSim h
      next xs _ =>
        rcases linked_cases (h.cut names) with ⟨a,b⟩ | ⟨x,y,a,b,k⟩
        · rw [a,b]; exact doneSim h
        rw [a,b]
        dsimp only
        by_cases ok : need m → op ≠ closLang.Install
        · rcases app_cases (vs := xs) k ok with ⟨e,he,hf⟩ | ⟨z,u,w,he,hf,g⟩
          · rw [he,hf]; exact doneSim ((k.inst _).flush _)
          · rw [he,hf]; exact doneSim ((g.inst _).set _ _)
        · intro hs
          apply False.elim
          apply ok
          intro n
          have q := hs n
          split at q <;> simp only [flush_state, if_true, set_var, install_sfs] at q <;> exact q.1
    case If =>
      (repeat' split) <;> first | exact doneSim h |
        exact ih _ _ (.inr ⟨Nat.le_refl _,by simp [dataLang.prog.If.sizeOf_spec]; omega⟩) h
    case Seq c d =>
      rcases nested (ih c s (.inr ⟨Nat.le_refl _, by simp [dataLang.prog.Seq.sizeOf_spec]; omega⟩) h)
        with ⟨a,b⟩ | ⟨r,u,w,e,f,k,l⟩
      · intro hs
        apply False.elim
        apply b
        have q := hs a
        split at q
        · exact (eval_growth _ _).safe q
        · exact q
      rw [e,f]
      split
      · exact ih d u (.inr ⟨l,by simp [dataLang.prog.Seq.sizeOf_spec]; omega⟩) k
      · exact doneSim k
    case Force ret loc src =>
      split
      · exact doneSim h
      next x _ =>
        split
        · (repeat' split) <;> first | exact doneSim h | exact doneSim (h.flush _) |
            exact doneSim ((h.localEnv _).set _ _)
        · rename_i y _
          rcases find_both h (some loc) [x,y] with ⟨a,b⟩ | ⟨xs,p,a,b,e,f,sz⟩
          · rw [a,b]; exact doneSim h
          rw [e,f]
          dsimp only
          split
          · split
            · exact doneSim h.clear
            · have k := h.dec.call xs sz
              have step : (call_env xs a (dec_clock s)).clock < s.clock := by
                simp only [call_env, dec_clock]
                omega
              rcases nested (ih p _ (.inl step) k) with ⟨a₁,a₂⟩ | ⟨r,u,w,ea,eb,g,lt⟩
              · intro hs
                apply False.elim
                apply a₂
                have z := hs a₁
                generalize evaluate (p, (call_env xs a (dec_clock s))) = ans at z ⊢
                rcases ans with ⟨_ | (vs | (_ | _)), u⟩ <;> dsimp only at z ⊢ <;> (repeat' split at z)
                all_goals first | exact z | (have hp := pop_growth (by assumption); exact hp.safe z) | exact safe_set z
              rw [ea,eb]
              cases r with
              | none => exact doneSim g
              | some r => exact doneSim g
          · split
            · exact doneSim h
            next env _ =>
              split
              · exact doneSim ((h.dec.push env False).call xs sz).clear
              · try rw [evaluateAux_fix_clock, evaluateAux_fix_clock]
                have k := (h.dec.push env False).call xs sz
                have step : (call_env xs a (push_env env False (dec_clock s))).clock < s.clock := by
                  simp only [call_env, evaluateAux_push_env_clock, dec_clock]
                  omega
                rcases nested (ih p _ (.inl step) k) with ⟨a₁,a₂⟩ | ⟨r,u,w,ea,eb,g,lt⟩
                · intro hs
                  apply False.elim
                  apply a₂
                  have z := hs a₁
                  generalize evaluate (p, (call_env xs a (push_env env False (dec_clock s)))) = ans at z ⊢
                  rcases ans with ⟨_ | (vs | (_ | _)), u⟩ <;> dsimp only at z ⊢ <;> (repeat' split at z)
                  all_goals first | exact z | (have hp := pop_growth (by assumption); exact hp.safe z) | exact safe_set z
                rw [ea,eb]
                cases r with
                | none => exact doneSim g
                | some r =>
                  cases r with
                  | Rval vs =>
                    dsimp only
                    split
                    · rcases linked_cases g.pop with ⟨x,y⟩ | ⟨i,j,x,y,z⟩
                      · rw [x,y]; exact doneSim g
                      · rw [x,y]; exact doneSim (z.set _ _)
                    · exact doneSim g
                  | Rerr err => exact doneSim g
        · exact doneSim h
    case Call ret dest args handler =>
      split
      · exact doneSim h
      next vs _ =>
        rcases find_both h dest vs with ⟨a,b⟩ | ⟨xs,p,a,b,e,f,sz⟩
        · rw [a,b]; exact doneSim h
        rw [e,f]
        dsimp only
        split
        · split
          · split
            · exact doneSim (h.flush _)
            · have k := h.dec.call xs sz
              have step : (call_env xs a (dec_clock s)).clock < s.clock := by
                simp only [call_env, dec_clock]
                omega
              rcases nested (ih p _ (.inl step) k) with ⟨a₁,a₂⟩ | ⟨r,u,w,ea,eb,g,lt⟩
              · intro hs
                apply False.elim
                apply a₂
                have z := hs a₁
                generalize evaluate (p, (call_env xs a (dec_clock s))) = ans at z ⊢
                rcases ans with ⟨_ | (vs | (_ | _)), u⟩ <;> dsimp only at z ⊢ <;> (repeat' split at z)
                all_goals first | exact z | (have hp := pop_growth (by assumption); exact hp.safe z) | exact safe_set z
              rw [ea,eb]
              cases r with
              | none => exact doneSim g
              | some r => exact doneSim g
          · exact doneSim h
        · split
          · exact doneSim h
          split
          · exact doneSim h
          next env _ =>
            split
            · exact doneSim ((h.dec.push env (IS_SOME handler)).call xs sz).clear
            · try rw [evaluateAux_fix_clock, evaluateAux_fix_clock]
              have k := (h.dec.push env (IS_SOME handler)).call xs sz
              have step : (call_env xs a (push_env env (IS_SOME handler) (dec_clock s))).clock < s.clock := by
                simp only [call_env, evaluateAux_push_env_clock, dec_clock]
                omega
              rcases nested (ih p _ (.inl step) k) with ⟨a₁,a₂⟩ | ⟨r,u,w,ea,eb,g,lt⟩
              · intro hs
                apply False.elim
                apply a₂
                have z := hs a₁
                generalize evaluate (p, (call_env xs a (push_env env (IS_SOME handler) (dec_clock s)))) = ans at z ⊢
                rcases ans with ⟨_ | (vs | (_ | _)), u⟩ <;> dsimp only at z ⊢ <;> (repeat' split at z)
                all_goals first | exact z | (have hp := pop_growth (by assumption); exact hp.safe z) | exact safe_set z
              rw [ea,eb]
              cases r with
              | none => exact doneSim g
              | some r =>
                cases r with
                | Rval vs =>
                  dsimp only
                  split
                  · rcases linked_cases g.pop with ⟨x,y⟩ | ⟨i,j,x,y,z⟩
                    · rw [x,y]; exact doneSim g
                    · rw [x,y]; exact doneSim (z.setMany _ _)
                  · exact doneSim g
                | Rerr err =>
                  cases err with
                  | Rabort => exact doneSim g
                  | Rraise =>
                    dsimp only
                    split
                    · exact doneSim g
                    · apply ih _ _ _ (g.set _ _)
                      exact .inl (Nat.lt_of_le_of_lt lt step)


theorem observe (a : Answer × state α γ) (z : ffi.behaviour)
    (P : result (List v) v → ffi.outcome → Prop) :
    (∃ s r out, a = (some r,s) ∧ P r out ∧ z = ffi.Terminate out s.ffi.io_events) =
    (∃ r out, a.1 = some r ∧ P r out ∧ z = ffi.Terminate out a.2.ffi.io_events) := by
  apply propext
  constructor
  · rintro ⟨s,r,out,h,hp,hz⟩
    rw [h]
    exact ⟨r,out,rfl,hp,hz⟩
  · rintro ⟨r,out,h,hp,hz⟩
    exact ⟨a.2,r,out,by rw [← h],hp,hz⟩

end Aux.M17PartR
