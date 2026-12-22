import CakeML.Compiler.Inference.Proofs.EnvRel

namespace Aux.M3PartD
open HOL ast infer_t infer inferProps envRel typeSystem

theorem simple_types (op : op) (ts : List typeSystem.t) (t : typeSystem.t)
    (simple : (op_simple_constraints op).1) (typed : type_op op ts t) :
    let (_,args,ret) := op_simple_constraints op
    MAP convert_t args = ts ∧ convert_t ret = t ∧ EVERY (check_t 0 EMPTY) args ∧ check_t 0 EMPTY ret := by
  have rep (xs : List typeSystem.t) (tc) (h : EVERY (· = Tapp [] tc) xs) :
      MAP convert_t (REPLICATE xs.length (Tem tc)) = xs ∧
      EVERY (check_t 0 EMPTY) (REPLICATE xs.length (Tem tc)) := by
    induction xs with
    | nil => simp [MAP,REPLICATE,EVERY]
    | cons x xs ih =>
      obtain ⟨rfl,ht⟩ := h
      obtain ⟨hm,hc⟩ := ih ht
      exact ⟨(List.cons.injEq _ _ _ _).mpr ⟨by simp [Tem,convert_t],hm⟩,by simpa [REPLICATE,EVERY,Tem,check_t] using hc⟩
  unfold type_op at typed
  split at typed <;> try contradiction
  all_goals try simp_all [op_simple_constraints,MAP,EVERY,Tem,check_t,convert_t,Ttup,Tlist,Tbool,
    Tint,Tword8array,Tword8,Tstring,Tchar,t_of_t_num_of]
  all_goals try grind only
  all_goals obtain ⟨hall,rfl,arity⟩ := typed
  all_goals simp [op_simple_constraints,arity,Tem,convert_t,check_t,t_of_t_num_of] at *
  all_goals exact rep _ _ hall

end Aux.M3PartD
