import CakeML.Aux.M20PartK.Sections
import CakeML.Compiler.Backend.Semantics.StackSem

namespace Aux.M20PartK

open Classical HOL labLang stack_to_lab misc

theorem emitted (a b : Nat) (t : Prop) (p : stackLang.prog) (n m : Nat)
    (cs bs : List Nat) (h : IN (a,b) (stackSem.get_labels p)) :
    Label a b 0 ∈ append (flatten t p n m cs bs).1 := by
  cases p <;> simp only [stackSem.get_labels, IN, UNION, EMPTY] at h
  case Seq p q =>
    have hp := emitted a b False p n m cs bs
    have hq := emitted a b False q n (flatten False p n m cs bs).2.2 cs bs
    simp only [flatten]
    split <;> simp only [append_pair, List.mem_append] <;> grind [IN]
  case If c r ri p q =>
    have hp := emitted a b False p n m cs bs
    have hq := emitted a b False q n (flatten False p n m cs bs).2.2 cs bs
    simp only [flatten]
    have hs : ¬stackSem.get_labels .Skip (a,b) := by simp [stackSem.get_labels, EMPTY]
    (repeat' split) <;> simp only [append_pair, append_list, List.mem_append] <;> grind [IN]
  case Loop p =>
    have hp := emitted a b False p n (m+2) (m :: cs) ((m+1) :: bs) h
    simp only [flatten]
    simp only [append_pair, List.mem_append]
    exact .inl (.inr hp)
  case Call ret dest handler =>
    rcases ret with _ | ⟨p, lr, i, j⟩
    · exact False.elim h
    have hp := emitted a b False p n m cs bs
    rcases handler with _ | ⟨q, k, l⟩
    · simp only [flatten]
      simp only [stackSem.get_labels, UNION, INSERT, EMPTY, Prod.mk.injEq] at h
      simp only [append_pair, append_list, List.mem_append, List.mem_cons]
      grind [IN]
    · have hq := emitted a b False q n (flatten False p n m cs bs).2.2 cs bs
      simp only [flatten]
      simp only [stackSem.get_labels, UNION, INSERT, Prod.mk.injEq] at h
      simp only [append_pair, append_list, List.mem_append, List.mem_cons]
      grind [IN]
  all_goals contradiction
termination_by structural p

end Aux.M20PartK
