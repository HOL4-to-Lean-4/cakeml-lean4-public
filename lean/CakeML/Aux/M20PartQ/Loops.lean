import CakeML.Aux.M20PartQ.Transfers

noncomputable section
namespace Aux.M20PartQ
open Classical HOL stackSem stackLang stackProps stack_rawcall
open backend_common (metadata)
open sptree (lookup domain)
variable {α C F : Type} {b : Code} {i : spt Nat} {s u : state α C F} {p q : prog}
  {r : Option (result α)}

theorem contSpace (h : cont_loop r) :
    r ≠ some .TimeOut ∧ r ≠ some (.Halt (.Word (n2w 2))) := by
  constructor <;> intro e <;> rw [e] at h <;> exact h

theorem exitSpace {k m : Nat} (e : ExactSpace r k m) : ExactSpace (exit_loop r) k m := by
  intro h
  apply e
  constructor
  · intro he; rw [he] at h; exact h.1 rfl
  · intro he; rw [he] at h; exact h.2 rfl

theorem simLoop (ok : Ok i s.code) (ih : Smaller s) (hp : Sim s b p (comp i p)) :
    Sim s b (.Loop p) (.Loop (comp i p)) := by
  intro r u ev ne
  rw [evaluate,fix_clock_evaluate] at ev
  generalize he : evaluate (p,s) = z at ev
  obtain ⟨o,t⟩ := z
  have eno : o ≠ some .Error := by
    intro eo
    subst o
    simp only [cont_loop,if_false,exit_loop] at ev
    cases ev
    contradiction
  obtain ⟨d,c,k,hc,ec,ek⟩ := hp he eno
  dsimp only at ev
  split at ev
  · rename_i cont
    rw [ek (contSpace cont)] at ec
    split at ev
    · rename_i hz
      cases ev
      refine ⟨d,c,t.stack_space,hc,?_,fun _ => rfl⟩
      rw [evaluate,fix_clock_evaluate,ec]
      simp only [cont,if_true,if_pos hz]
      rfl
    · rename_i nz
      have le := evaluate_clock _ _ _ _ he
      have sim := (ih (.Loop p) (dec_clock t) c i (by simp only [dec_clock]; omega)
        hc (okAfter (u := t) ok he)).2
      obtain ⟨m,a,l,ha,ea,el⟩ := sim ev ne
      refine ⟨d+m,a,l,ha,?_,el⟩
      rw [evaluate,fix_clock_evaluate,addEval ec (contSpace cont).1 m]
      simp only [cont,if_true,if_neg (show t.clock + m ≠ 0 by omega)]
      change evaluate (_,dec_clock (start t c m)) = _
      rw [decStart nz]
      rw [comp] at ea
      exact ea
  · rename_i stop
    cases ev
    refine ⟨d,c,k,hc,?_,exitSpace ek⟩
    rw [evaluate,fix_clock_evaluate,ec]
    simp only [if_neg stop]

end Aux.M20PartQ
end
