import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackAlloc
import CakeML.Compiler.Backend.StackRemove

namespace Aux.M20PartN
open HOL stackLang stackProps stack_remove

/-- Instructions in the collector neither reference labels nor access shared memory. -/
def plain : prog → Bool
  | .Seq p q | .If _ _ _ p q => plain p && plain q
  | .Loop p => plain p
  | .Call .. | .JumpLower .. | .RawCall .. | .LocValue .. | .StoreConsts ..
  | .ShMemOp .. => false
  | _ => true

theorem plain_spec (p : prog) :
    plain p = true → get_code_labels p = EMPTY ∧ no_shmemop p := by
  have un : UNION (EMPTY : HOL.set (Nat × Nat)) EMPTY = EMPTY := by
    funext x
    simp [UNION, EMPTY]
  fun_induction plain p <;> simp [get_code_labels, no_shmemop]
  case case10 q _ _ _ _ _ _ _ _ _ =>
    cases q <;> first | rfl | exact ⟨rfl, trivial⟩ | grind
  all_goals grind

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem gc_plain (aw : asm.arch_width) (c : data_to_word.config) :
    plain (stack_alloc.word_gc_code aw c) = true := by
  unfold stack_alloc.word_gc_code
  split
  · rfl
  · rfl
  · rename_i gs _
    cases gs <;> rfl

theorem store_empty (aw : asm.arch_width) (a t : Nat) (xs : List (Int ⊕ Nat)) :
    get_code_labels (store_list_code aw a t xs) = EMPTY := by
  funext x
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    cases h <;> simp [store_list_code, list_Seq, get_code_labels, UNION, EMPTY,
      const_inst, store_inst, add_bytes_in_word_inst, ih]

set_option maxRecDepth 2048 in
theorem init_labels (x : Nat × Nat) (aw : asm.arch_width) (gen : Prop) (mh k : Nat) :
    get_code_labels (init_code aw gen mh k) x → x = (1, 0) := by
  simp [init_code, init_memory, list_Seq, get_code_labels, UNION, INSERT, EMPTY,
    move, sub_inst, right_shift_inst, left_shift_inst, add_inst, const_inst,
    load_inst, add_bytes_in_word_inst, store_inst, store_empty]

end Aux.M20PartN
