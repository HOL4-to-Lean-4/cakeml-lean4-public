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


theorem appList {α : Type} (l : List α) : append (.List l) = l := List.append_nil _

theorem lineOK (t : Prop) (p : prog) (n m : Nat) (cs bs : List Nat) (c : asm.asm_config)
    (hp : stack_asm_ok c p) :
    EVERY (line_ok_pre c) (append (flatten t p n m cs bs).1) := by
  induction p using progInd generalizing t m cs bs
  case cShMemOp op r ad =>
    cases ad
    rename_i a w
    change asm.reg_ok r c ∧ asm.reg_ok a c ∧ (@ite Prop (op = .Load ∨ op = .Store ∨ op = .Load32 ∨ op = .Store32) (Classical.propDecidable _) (asm.addr_offset_ok c w)
      (@ite Prop (op = .Load16 ∨ op = .Store16) (Classical.propDecidable _) (asm.hw_offset_ok c w ∧ c.ISA ≠ .Ag32) (asm.byte_offset_ok c w))) at hp
    cases op <;> simp [ flatten, appList, EVERY, line_ok_pre,
      lab_to_target.compile_shmem, asm.asm_ok, asm.inst_ok] at hp ⊢ <;> exact hp
  all_goals
    first | cases ‹Nat ⊕ Nat› | skip
    all_goals
      simp only [stack_asm_ok] at hp
      simp only [flatten]
      repeat' split
      all_goals
        try simp only [app, appList, everyApp, EVERY, line_ok_pre, compile_jump,
          lab_to_target.compile_shmem, asm.asm_ok, asm.inst_ok, asm.reg_ok,
          true_and, and_true]
        try solve
          | exact hp
          | trivial
          | (repeat' apply And.intro) <;>
            first | apply_assumption <;> exact hp | apply_assumption <;> exact hp.1 |
              apply_assumption <;> exact hp.2 | apply_assumption <;> exact hp.2.1 |
              apply_assumption <;> exact hp.2.2 | exact hp.1.1 | exact hp.1.2
end Aux.M20PartM
