import CakeML.Aux.M20PartM.Basic

noncomputable section
namespace Aux.M20PartM
open Classical HOL stackProps stack_to_lab labProps
open labLang hiding prog
open misc (append app_list)
open stackLang (prog)
open backend_common (metadata)
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false


open stack_remove
open asm (arch_width)
set_option maxRecDepth 4000

def generated (m : Nat) (x : Nat × Nat) (p : prog) :=
  (stackProps.get_code_labels p x → x = (stack_err_lab,0)) ∧ ¬stack_get_handler_labels m p x

variable (m : Nat) (x : Nat × Nat) (aw : arch_width) (jump : Prop) (k n : Nat)

theorem gen_upshift : generated m x (upshift aw k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [upshift]
    split
    · simp [generated, stackProps.get_code_labels, stack_get_handler_labels, EMPTY,
        UNION, INSERT, single_stack_free, halt_inst, stackLang.const_inst]
    · have h := ih (n - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      simp only [generated, stackProps.get_code_labels, stack_get_handler_labels, EMPTY,
        UNION, INSERT, single_stack_free, halt_inst, stackLang.const_inst] at *
      all_goals grind only

theorem gen_downshift : generated m x (downshift aw k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [downshift]
    split
    · simp [generated, stackProps.get_code_labels, stack_get_handler_labels, EMPTY,
        UNION, INSERT, single_stack_free, halt_inst, stackLang.const_inst]
    · have h := ih (n - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      simp only [generated, stackProps.get_code_labels, stack_get_handler_labels, EMPTY,
        UNION, INSERT, single_stack_free, halt_inst, stackLang.const_inst] at *
      all_goals grind only

theorem gen_stack_free : generated m x (stack_free aw k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [stack_free]
    split
    · simp [generated, stackProps.get_code_labels, stack_get_handler_labels, EMPTY]
    split
    · simp [generated, stackProps.get_code_labels, stack_get_handler_labels, EMPTY,
        UNION, INSERT, single_stack_free, halt_inst, stackLang.const_inst]
    · have h := ih (n - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      simp only [generated, stackProps.get_code_labels, stack_get_handler_labels, EMPTY,
        UNION, INSERT, single_stack_free, halt_inst, stackLang.const_inst] at *
      all_goals grind only

theorem gen_stack_alloc : generated m x (stack_alloc aw jump k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [stack_alloc]
    split
    · simp [generated, stackProps.get_code_labels, stack_get_handler_labels, EMPTY]
    split
    · unfold single_stack_alloc
      split <;> simp [generated, stackProps.get_code_labels, stack_get_handler_labels, EMPTY,
        UNION, INSERT, single_stack_free, halt_inst, stackLang.const_inst]
    · have h := ih (n - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      unfold single_stack_alloc
      split <;> simp only [generated, stackProps.get_code_labels, stack_get_handler_labels, EMPTY,
        UNION, INSERT, single_stack_free, halt_inst, stackLang.const_inst] at *
      all_goals grind only

theorem removeLabels (off : Int × Int) (p : prog) :
    (stackProps.get_code_labels (comp aw jump off k p) x →
      x = (stack_err_lab,0) ∨ stackProps.get_code_labels p x) ∧
    (stack_get_handler_labels m (comp aw jump off k p) x ↔ stack_get_handler_labels m p x) := by
  induction p using progInd
  case' cStackFree r => have h := gen_stack_free m x aw k r
  case' cStackAlloc r => have h := gen_stack_alloc m x aw jump k r
  case' cStackStore r i =>
    have h := gen_upshift m x aw k i
    have g := gen_downshift m x aw k i
  case' cStackLoad r i => have h := gen_upshift m x aw r i
  all_goals
    first | cases ‹stackLang.store_name› | cases ‹Nat ⊕ Nat› | skip
    all_goals
      simp only [comp]
      repeat' split
      all_goals
        simp only [generated, stack_store, stack_load, copy_loop, copy_each,
          stackLang.move, stackLang.load_inst, stackLang.store_inst, stackLang.left_shift_inst,
      stackLang.right_shift_inst, stackLang.add_bytes_in_word_inst, stackLang.add_inst,
      stackLang.sub_inst, stackLang.const_inst, stackLang.While, stackLang.list_Seq, stackProps.get_code_labels,
          stack_get_handler_labels, UNION, INSERT, EMPTY, or_false, false_or] at *
        <;> grind only

theorem noStoreLabels (a t : Nat) (l : List (Int ⊕ Nat)) :
    ¬stackProps.get_code_labels (store_list_code aw a t l) x := by
  induction l with
  | nil => exact id
  | cons u us ih =>
    cases u <;> simp [store_list_code, stackLang.move, stackLang.load_inst, stackLang.store_inst, stackLang.left_shift_inst,
      stackLang.right_shift_inst, stackLang.add_bytes_in_word_inst, stackLang.add_inst,
      stackLang.sub_inst, stackLang.const_inst, stackLang.While, stackLang.list_Seq, stackProps.get_code_labels, EMPTY, UNION, ih]

theorem initLabels (start mh : Nat) (gen : Prop) :
    EVERY (fun p => SUBSET (stackProps.get_code_labels p) (LIST_TO_SET [(1, 0), (start, 0)]))
      (MAP (Prod.fst ∘ Prod.snd) (init_stubs aw gen mh k start)) := by
  simp only [MAP, init_stubs, List.map_cons, List.map_nil, Function.comp_apply, EVERY,
    init_code, init_memory, halt_inst, stackLang.move, stackLang.load_inst, stackLang.store_inst, stackLang.left_shift_inst,
      stackLang.right_shift_inst, stackLang.add_bytes_in_word_inst, stackLang.add_inst,
      stackLang.sub_inst, stackLang.const_inst, stackLang.While, stackLang.list_Seq, stackProps.get_code_labels,
    EMPTY, UNION, INSERT, SUBSET, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false,
    false_or, and_true]
  grind only [noStoreLabels]

end Aux.M20PartM
