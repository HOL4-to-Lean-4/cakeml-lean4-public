import CakeML.Compiler.Backend.Bvl

open Classical
noncomputable section
namespace bvl_jump
open HOL bvl
set_option maxHeartbeats 4000000

/- HOL4: Definition JumpList_def:
  (JumpList n xs =
     let l = LENGTH xs in
       if l = 0 then Op (IntOp (Const 0)) [] else
       if l = 1 then HD xs else
         let k = l DIV 2 in
         let ys = TAKE k xs in
         let zs = DROP k xs in
         let lt = (if n + l < 1000000 /\ n + k < 1000000
                   then Op (IntOp (Smallnum SmallLess)) [Op (IntOp (Const (&(n+k)))) []; Var 0]
                   else Op (IntOp Less) [Op (IntOp (Const (&(n+k)))) []; Var 0]) in
           If lt (JumpList n ys) (JumpList (n + k) zs)) -/
def JumpList (n : Nat) (xs : List exp) : exp :=
  let l := xs.length
  if h : l = 0 then .Op (.IntOp (.Const 0)) [] else
  if h' : l = 1 then HD xs else
  let k := l / 2
  let cmp : closLang.int_op := if n+l < 1000000 ∧ n+k < 1000000 then .Smallnum .SmallLess else .Less
  let lt := Op (.IntOp cmp) [Op (.IntOp (.Const (Int.ofNat (n+k)))) [], Var 0]
  .If lt (JumpList n (xs.take k)) (JumpList (n+k) (xs.drop k))
termination_by xs.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; dsimp [l] at h h'; omega

/- HOL4: Definition Jump_def:
  Jump x xs = Let [x] (JumpList 0 xs) -/
def Jump (x : exp) (xs : List exp) := Let [x] (JumpList 0 xs)

end bvl_jump
