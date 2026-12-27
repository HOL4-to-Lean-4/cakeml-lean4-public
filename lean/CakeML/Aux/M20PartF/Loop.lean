import Lean
import CakeML.Aux.M20PartF.Refs

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
namespace Aux.M20PartF

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
open wordSem (Word Loc word_loc)
variable {α β γ : Type}

open word_gcFunctions
open asm (arch_width arch_width_bits arch_bytes arch_shift)
open backend_common (word_shift)
open data_to_word (config)

variable (conf : config) (k : Nat) (a i pa ib pb old : word α)
    (m : word α → word_loc α) (dm : HOL.set (word α))

/- Name the worker used by the translated loop so that its two counters can
    be varied independently. The type is checked against the worker itself. -/
open Lean Meta Elab Tactic in
def loopFn : ∀ {α : Type}, Nat → Nat → config →
    word α → word α → word α → word α → word α → word α → word α →
    (word α → word_loc α) → HOL.set (word α) →
    word α × word α × word α × word α × (word α → word_loc α) × Prop := by
  run_tac
    let info ← getConstInfo ``word_gcFunctions.word_gen_gc_move_loop
    let some body := info.value? | throwError "missing loop body"
    let some f := body.find? (fun e => e.constName?.any (fun n => n.getString! == "wordGenGcMoveLoopFuel"))
      | throwError "missing loop worker"
    closeMainGoalUsing `loopFn fun _ _ => pure f

open Lean Meta Elab Tactic in
theorem loopFn_eq (fuel : Nat) (stop : word α) :
    loopFn fuel k conf a i pa ib pb stop old m dm =
    if stop = pb then
      if a = pa then (i,pa,ib,pb,m,True) else
      let (i1,p1,b1,d1,m1,c1) := word_gen_gc_move_data conf (dimword α) (a,i,pa,ib,pb,old,m,dm)
      if k = 0 then (i1,p1,b1,d1,m1,False) else
      let (i2,p2,b2,d2,m2,c2) := loopFn fuel (k-1) conf p1 i1 p1 b1 d1 stop old m1 dm
      (i2,p2,b2,d2,m2,c1 ∧ c2)
    else
      let (_,i1,p1,b1,d1,m1,c1) := word_gen_gc_move_refs conf (dimword α) (pb,stop,i,pa,ib,pb,old,m,dm)
      if k = 0 then (i1,p1,b1,pb,m1,False) else
      let (i2,p2,b2,d2,m2,c2) := loopFn fuel (k-1) conf a i1 p1 b1 d1 pb old m1 dm
      (i2,p2,b2,d2,m2,c1 ∧ c2) := by
  unfold loopFn
  run_tac
    let some (_,lhs,_) := (← getMainTarget).eq? | throwError "expected equality"
    let some eqs ← getEqnsFor? lhs.getAppFn.constName?.get! | throwError "missing equation"
    closeMainGoalUsing `loopFn_eq fun _ _ => pure (mkAppN (mkConst eqs[0]!) lhs.getAppArgs)


theorem loop_independent (f g : Nat) (stop : word α) :
    loopFn f k conf a i pa ib pb stop old m dm =
    loopFn g k conf a i pa ib pb stop old m dm := by
  induction k generalizing a i pa ib pb stop m with
  | zero =>
    rw [loopFn_eq,loopFn_eq conf 0 _ _ _ _ _ _ _ _ g]
    simp only [↓reduceIte]
  | succ k ih =>
    rw [loopFn_eq,loopFn_eq conf (k+1) _ _ _ _ _ _ _ _ g]
    simp only [Nat.add_sub_cancel,ih]

theorem loop_initial (stop : word α) :
    (stop = pb ∧ a = pa ∧ word_gen_gc_move_loop conf 0 (a,i,pa,ib,pb,stop,old,m,dm) =
      (i,pa,ib,pb,m,True)) ∨
    (word_gen_gc_move_loop conf 0 (a,i,pa,ib,pb,stop,old,m,dm)).2.2.2.2.2 = False := by
  change (stop = pb ∧ a = pa ∧ loopFn 0 0 conf a i pa ib pb stop old m dm = _) ∨
    (loopFn 0 0 conf a i pa ib pb stop old m dm).2.2.2.2.2 = False
  rw [loopFn_eq]
  simp only [↓reduceIte]
  repeat' split
  all_goals simp_all

theorem loop_eq (stop : word α) :
    word_gen_gc_move_loop conf (k+1) (a,i,pa,ib,pb,stop,old,m,dm) =
    if stop = pb then
      if a = pa then (i,pa,ib,pb,m,True) else
      let (i1,p1,b1,d1,m1,c1) := word_gen_gc_move_data conf (dimword α) (a,i,pa,ib,pb,old,m,dm)
      if k+1 = 0 then (i1,p1,b1,d1,m1,False) else
      let (i2,p2,b2,d2,m2,c2) := word_gen_gc_move_loop conf k (p1,i1,p1,b1,d1,stop,old,m1,dm)
      (i2,p2,b2,d2,m2,c1 ∧ c2)
    else
      let (_,i1,p1,b1,d1,m1,c1) := word_gen_gc_move_refs conf (dimword α) (pb,stop,i,pa,ib,pb,old,m,dm)
      if k+1 = 0 then (i1,p1,b1,pb,m1,False) else
      let (i2,p2,b2,d2,m2,c2) := word_gen_gc_move_loop conf k (a,i1,p1,b1,d1,pb,old,m1,dm)
      (i2,p2,b2,d2,m2,c1 ∧ c2) := by
  change loopFn (k+1) (k+1) conf a i pa ib pb stop old m dm = _
  rw [loop_independent conf (k+1) _ _ _ _ _ _ _ _ _ k,loopFn_eq]
  rfl


end Aux.M20PartF
