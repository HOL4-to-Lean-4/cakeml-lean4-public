import CakeML.Compiler.Inference.Proofs.InferSound

namespace Aux.M8PartB
open HOL infer inferProps

theorem widenTids {m n : Nat} (h : m ≤ n) (ie : inf_env)
    (he : inf_set_tids_ienv (count m) ie) : inf_set_tids_ienv (count n) ie := by
  obtain ⟨ht,hc,hv⟩ := he
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨a,b⟩ hx i hi
    exact Nat.lt_of_lt_of_le (ht x (a,b) hx i hi) h
  · rintro x ⟨a,b,c⟩ hx
    obtain ⟨hb,hc'⟩ := hc x (a,b,c) hx
    refine ⟨(Aux.EVERY_iff _ _).mpr ?_,Nat.lt_of_lt_of_le hc' h⟩
    intro t ht' i hi
    exact Nat.lt_of_lt_of_le ((Aux.EVERY_iff _ _).mp hb t ht' i hi) h
  · rintro x ⟨a,b⟩ hx i hi
    exact Nat.lt_of_lt_of_le (hv x (a,b) hx i hi) h

end Aux.M8PartB
