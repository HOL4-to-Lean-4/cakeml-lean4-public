import CakeML.Aux.M17PartW.Simple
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

theorem Run.move (h : Run m False t ks r s p [i] n) (a : Has t.locals ks) (le : n ≤ j) :
    Run m False t ks r s (.Seq p (.Move j i)) [j] (j+1) := by
  obtain ⟨u,b,⟨ys,rfl,_,f,g,c⟩|⟨d,f,c⟩⟩ := h
  · obtain ⟨x,hx,rfl⟩ := readOne c
    have fr : Frame t u ks j := {g with bound := g.bound.mono le}
    exact Run.val (u := dataSem.set_var j x u) b (by simp) (by rw [seq_eval,f]; simp only [↓reduceIte]; rw [dataSem.evaluate,hx])
      (fr.write a x) (written _ _ _)
  exact Run.done b (by simp [seq_eval,f]) c

theorem Run.retarget (h : Run m True t ks r s p js n) : Run m True t ks r s p corr i := by
  obtain ⟨w,d,hr,fw,c⟩ := h.stop (by simp)
  exact Run.done hr fw c

theorem Run.finish (h : Run m False t ks r s p js n) :
    Run m tail t ks r s (.Seq p (if tail then .Return js else .Skip)) js n := by
  obtain ⟨u,b,⟨ys,rfl,_,f,g,c⟩|⟨d,f,c⟩⟩ := h
  · by_cases ht : tail
    · obtain ⟨zs,hz,rfl⟩ := c.get
      exact Run.done (b.flush False)
        (by rw [seq_eval,f,if_pos ht]; simp only [↓reduceIte]; rw [dataSem.evaluate,hz])
        (.value zs ht (g.same.trans (by simp [Same,dataSem.flush_state])))
    · exact Run.val b ht
        (by rw [seq_eval,f,if_neg ht]; simp only [↓reduceIte]; rw [dataSem.evaluate]) g c
  · refine Run.done (d := d) b (by simp [seq_eval,f]) ?_
    cases c with
    | value _ ht => contradiction
    | ret xs hs => exact .ret xs hs
    | exn x hj => exact .exn x hj
    | abort e => exact .abort e

theorem simIf (hb : ∀ z b, dataSem.isBool b z = (bvlSem.Boolv b = m.val z))
    (ih : Sim m [x] env s)
    (yes : ∀ vs s₁, bviSem.evaluate ([x],env,s) = (Rval vs,s₁) →
      bvlSem.Boolv True = HD vs → Sim m [y] env s₁)
    (no : ∀ vs s₁, bviSem.evaluate ([x],env,s) = (Rval vs,s₁) →
      bvlSem.Boolv True ≠ HD vs → bvlSem.Boolv False = HD vs → Sim m [z] env s₁) :
    Sim m [.If x y z] env s := by
  intro r s' t n corr tail live p js i ev a sing g hc
  obtain ⟨c,b,k,hk⟩ := compiledOne n corr False live x
  obtain ⟨p₂,j,l,hl⟩ := compiledOne k corr tail live y
  obtain ⟨p₃,d,o,ho⟩ := compiledOne l corr tail live z
  have le := compile_LESS_EQ _ _ _ _ _ _ _ _ hl
  have le' := compile_LESS_EQ _ _ _ _ _ _ _ _ ho
  rw [compile,hk] at hc
  simp only [hl,ho,HD] at hc
  rw [bviSem.evaluate,bviSem.fix_clock_evaluate] at ev
  cases he : bviSem.evaluate ([x],env,s) with
  | mk res s₁ =>
    rw [he] at ev
    cases res with
    | Rerr e =>
      cases ev
      split at hc <;> cases hc <;> exact (ih he a (by simp) g hk).err
    | Rval vs =>
      obtain ⟨u,h,f,fr,corr'⟩ := (ih he a (by simp) val_good hk).normal
      obtain ⟨v,hv,rfl⟩ := readOne corr'
      have ini := fr.next a h
      simp only [HD] at ev
      split at ev
      next hy =>
        have run := yes _ _ he hy ev ini sing (g.next fr.same) hl
        cases Classical.em tail with
        | inl ht =>
          have et := propext (iff_true_intro ht)
          subst tail
          rw [if_pos trivial] at hc; cases hc
          exact (run.retarget.congr (by rw [dataSem.evaluate.eq_9,hv]; simp [hb,hy])).pre f fr
        | inr ht =>
          have et := propext (iff_false_intro ht)
          subst tail
          rw [if_neg (by simp)] at hc; cases hc
          exact ((run.move ini.all le').congr (by rw [dataSem.evaluate.eq_9,hv]; simp [hb,hy])).pre f fr
      next hy =>
        split at ev
        next hz =>
          have run := no _ _ he hy hz ev (ini.mono le) sing (g.next fr.same) ho
          cases Classical.em tail with
          | inl ht =>
            have et := propext (iff_true_intro ht)
            subst tail
            rw [if_pos trivial] at hc; cases hc
            exact (run.retarget.congr (by rw [dataSem.evaluate.eq_9,hv]; simp [hb,hy,hz])).pre f fr
          | inr ht =>
            have et := propext (iff_false_intro ht)
            subst tail
            rw [if_neg (by simp)] at hc; cases hc
            exact ((run.move ini.all (Nat.le_refl _)).congr
              (by rw [dataSem.evaluate.eq_9,hv]; simp [hb,hy,hz])).pre f fr
        · cases ev; exact (g.1 rfl).elim

end Aux.M17PartW
