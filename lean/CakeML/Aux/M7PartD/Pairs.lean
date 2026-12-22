import CakeML.Translator.OkasakiExamples.BankersQueue

namespace Aux.M7PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And

theorem pairEval {α β : Type} {a : α → v → Prop} {b : β → v → Prop}
    {x : α} {y : β} {p q : ast.exp} {e : sem_env v}
    (hp : Eval e p (a x)) (hq : Eval e q (b y)) :
    Eval e (ast.Con none [p,q]) (PAIR_TYPE a b (x,y)) := by
  apply Eval_Con_NONE _ _ [(a x,p),(b y,q)]
  refine ⟨⟨hp,hq,trivial⟩,?_⟩
  rintro (_|⟨i,_|⟨j,_|js⟩⟩) g <;> simp [LIST_REL] at g
  exact ⟨i,j,rfl,g⟩

end Aux.M7PartD
