import CakeML.Aux.M20PartQ.Optimize

noncomputable section
namespace Aux.M20PartQ
open Classical HOL stackSem stackLang stackProps stack_rawcall
open backend_common (metadata)
open sptree (lookup domain)
variable {α C F : Type} {b : Code} {i : spt Nat} {s u : state α C F} {p q : prog}
  {r : Option (result α)}

theorem lexLe {a b n m : Nat} (h : a ≤ b) (g : n < m) :
    Prod.Lex (· < ·) (· < ·) (a,n) (b,m) := by
  rcases Nat.lt_or_eq_of_le h with l | rfl
  · exact Prod.Lex.left _ _ l
  · exact Prod.Lex.right _ g

set_option maxHeartbeats 3000000 in
theorem whole (D : Facts) (p : prog) (s : state α C F) (b : Code) (i : spt Nat)
    (h : Codes s.code b) (ok : Ok i s.code) : Both s b i p := by
  have smaller : Smaller s := fun q v c j lt hc oj => whole D q v c j hc oj
  cases ep : p
  case Seq a z =>
    apply seqBoth D h ok smaller
    exact simSeq (whole D a s b i h ok).2
      (fun u c le hc ou => (whole D z u c i hc ou).2) ok
  case If cmp x ri a z =>
    have sim := simIf cmp x ri _ _ (whole D a s b i h ok).2 (whole D z s b i h ok).2
    simp only [Both,comp_top,comp,and_self]
    exact sim
  case Loop a =>
    simp only [Both,comp_top,comp,and_self]
    exact simLoop ok smaller (whole D a s b i h ok).2
  case Call ret dest exc =>
    rcases ret with _ | ⟨a,v,l,m⟩
    · simp only [Both,comp_top,comp,and_self]
      exact simTail h smaller dest exc
    · have sim := simCall h ok smaller a v l m dest exc
      rcases exc with _ | ⟨e,x,y⟩ <;>
        simp only [Both,comp_top,comp,and_self] <;> exact sim
  case RawCall n =>
    simp only [Both,comp_top,comp,and_self]
    exact simRaw h smaller n
  case JumpLower x y n =>
    simp only [Both,comp_top,comp,and_self]
    exact simJump h smaller x y n
  all_goals
    simp only [Both,comp_top,comp,and_self]
    exact simAtomic D h _ (by trivial)
termination_by (s.clock,sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals try exact Prod.Lex.left _ _ (by omega)
  all_goals subst_vars
  all_goals try simp_wf
  all_goals apply lexLe <;> omega

end Aux.M20PartQ
end
