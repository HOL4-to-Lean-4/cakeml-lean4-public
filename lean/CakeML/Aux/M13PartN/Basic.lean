import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.Semantics.WordConvs

/-! Structural facts about the output of `word_to_stack.comp`. -/

open Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace Aux.M13PartN
open HOL asm wordLang stackLang backend_common misc word_to_stack

/-! ### `no_install` -/

theorem noi_load (l : List (Nat × Nat)) (p : stackLang.prog) :
    stackProps.no_install (wStackLoad l p) ↔ stackProps.no_install p := by
  induction l with
  | nil => simp [wStackLoad]
  | cons x xs ih => simp [wStackLoad, stackProps.no_install, ih]

theorem noi_write1 {g : Nat → stackLang.prog} {r : Nat} {kf : Nat × Nat × Nat}
    (h : ∀ x, stackProps.no_install (g x)) : stackProps.no_install (wRegWrite1 g r kf) := by
  unfold wRegWrite1; dsimp only; split <;> simp [stackProps.no_install, h]

theorem noi_write2 {g : Nat → stackLang.prog} {r : Nat} {kf : Nat × Nat × Nat}
    (h : ∀ x, stackProps.no_install (g x)) : stackProps.no_install (wRegWrite2 g r kf) := by
  unfold wRegWrite2; dsimp only; split <;> simp [stackProps.no_install, h]

theorem noi_moveSingle (x : Sum Nat Nat × Sum Nat Nat) (kf : Nat × Nat × Nat) :
    stackProps.no_install (wMoveSingle x kf) := by
  rcases x with ⟨a | a, b | b⟩ <;> simp [wMoveSingle, stackProps.no_install]

theorem noi_moveAux : ∀ xs kf, stackProps.no_install (wMoveAux xs kf)
  | [], _ => by simp [wMoveAux, stackProps.no_install]
  | [x], kf => by simp [wMoveAux, noi_moveSingle]
  | x :: y :: ys, kf => by
      simp [wMoveAux, stackProps.no_install, noi_moveSingle, noi_moveAux (y :: ys) kf]

theorem noi_live (bits : Nat) (l : cutsets) (bs : misc.app_list Nat × Nat) (kf : Nat × Nat × Nat) :
    stackProps.no_install (wLive bits l bs kf).1 := by
  unfold wLive; split <;> simp [stackProps.no_install]

theorem noi_stack_move (n a b c : Nat) (p : stackLang.prog) :
    stackProps.no_install (stack_move n a b c p) ↔ stackProps.no_install p := by
  induction n generalizing a with
  | zero => simp [stack_move]
  | succ n ih => simp [stack_move, stackProps.no_install, ih]

theorem noi_ret_aux (k f n : Nat) : stackProps.no_install (copy_ret_aux k f n) := by
  induction n with
  | zero => simp [copy_ret_aux, stackProps.no_install]
  | succ n ih => simp [copy_ret_aux, stackLang.list_Seq, stackProps.no_install, ih]

theorem noi_free (n : Nat) (p : stackLang.prog) :
    stackProps.no_install (SeqStackFree n p) ↔ stackProps.no_install p := by
  unfold SeqStackFree; split <;> simp [stackProps.no_install]

theorem noi_ret (perf b : Bool) (kf : Nat × Nat × Nat) (vs : List Nat) (p : stackLang.prog) :
    stackProps.no_install (copy_ret perf b kf vs p) ↔ stackProps.no_install p := by
  unfold copy_ret; dsimp only; split <;> simp [stackProps.no_install, noi_ret_aux, noi_free]

theorem noi_dest (d : Option Nat) (a : List Nat) (kf : Nat × Nat × Nat) :
    stackProps.no_install (call_dest d a kf).1 := by
  unfold call_dest; repeat' split
  all_goals simp [stackProps.no_install, noi_load]

theorem noi_inst (aw : arch_width) (i : asm.inst) (kf : Nat × Nat × Nat) :
    stackProps.no_install (wInst aw i kf) := by
  unfold wInst
  split
  all_goals (try dsimp only)
  all_goals (try simp only [noi_load])
  all_goals (try split)
  all_goals first
    | (simp [stackProps.no_install]; done)
    | (apply noi_write1; intro x; simp [stackProps.no_install]; done)
    | (apply noi_write2; intro x; apply noi_write1; intro y; simp [stackProps.no_install])

theorem noi_share (op : memop) (v : Nat) (a : addr) (kf : Nat × Nat × Nat) :
    stackProps.no_install (wShareInst op v a kf) := by
  unfold wShareInst
  split
  all_goals (dsimp only; simp only [noi_load])
  all_goals first
    | (simp [stackProps.no_install]; done)
    | (apply noi_write1; intro x; simp [stackProps.no_install]; done)

end Aux.M13PartN
