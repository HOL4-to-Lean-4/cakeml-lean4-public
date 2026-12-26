import CakeML.Aux.M11PartB.Runtime

open Classical
noncomputable section
namespace Aux.M11PartB

set_option maxHeartbeats 4000000 in
theorem evaluate_result_length {κ φ : Type} :
    ∀ (p : List bvi.exp × List bvlSem.v × bviSem.state κ φ) vals,
      ∀ (he : (bviSem.evaluate p).1 = .Rval vals), vals.length = p.1.length := by
  apply bviSem.evaluate.induct (motive := fun p => ∀ vals,
    ∀ (he : (bviSem.evaluate p).1 = .Rval vals), vals.length = p.1.length)
  all_goals intros
  all_goals expose_names
  all_goals try simp only [bviSem.evaluate.eq_1,bviSem.evaluate.eq_2,
    bviSem.evaluate.eq_3,bviSem.evaluate.eq_4,bviSem.evaluate.eq_5,bviSem.evaluate.eq_6,
    bviSem.evaluate.eq_7,bviSem.evaluate.eq_8,bviSem.evaluate.eq_9,bviSem.evaluate.eq_10,
    bviSem.evaluate.eq_11,bviSem.evaluate.eq_12] at he
  all_goals try have hf := congrArg Prod.fst h
  all_goals try have hc' := congrArg Prod.fst hc
  all_goals try simp only [bviSem.fix_clock] at hf hc'
  all_goals repeat' first
    | contradiction
    | split at he
  all_goals simp_all only [Prod.fst,semanticPrimitives.result.Rval.injEq,
    List.length_cons,List.length_nil]
  all_goals try omega
  all_goals try simp_all [bviSem.fix_clock]
  all_goals subst_vars
  all_goals try simp_all [bviSem.fix_clock]
  all_goals try exact ih1 _ he
  all_goals try exact ih2 _ he
  all_goals try exact ih3 _ he
  all_goals try simp_all [w]
  all_goals try exact False.elim (h _ _ (Prod.ext he rfl))
  all_goals try exact False.elim (h_1 _ _ (Prod.ext he rfl))

end Aux.M11PartB
