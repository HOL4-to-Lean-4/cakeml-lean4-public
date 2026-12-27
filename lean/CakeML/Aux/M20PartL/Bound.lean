import CakeML.Compiler.Backend.StackAlloc
import CakeML.Compiler.Backend.Semantics.StackProps

namespace Aux.M20PartL
open HOL stack_alloc

theorem bound (p : stackLang.prog) (m : Nat) (x : Nat × Nat) :
    m ≤ next_lab p m ∧ (x ∈ stackProps.extract_labels p → x.2 < next_lab p m) := by
  fun_induction next_lab p m
  case case8 =>
    rename_i q k _ _ _ hn hh hr hb
    cases q <;> try simp [stackProps.extract_labels]
    case Call =>
      rename_i ret d handler _ _ _
      rcases ret with _ | ⟨q,r,a,b⟩ <;> rcases handler with _ | ⟨q',c,e⟩
      · exact (hn _ rfl).elim
      · exact (hh _ _ _ _ rfl).elim
      · exact (hr _ _ _ _ _ rfl).elim
      · exact (hb _ _ _ _ _ _ _ _ rfl).elim
    all_goals grind
  all_goals try simp only [stackProps.extract_labels,List.mem_append,List.mem_cons,List.not_mem_nil,
    MAX, false_implies,and_true] at *
  all_goals grind
end Aux.M20PartL
