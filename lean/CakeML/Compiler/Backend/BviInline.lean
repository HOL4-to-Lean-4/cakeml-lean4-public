import CakeML.Compiler.Backend.Bvi
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Prelude.Sptree

open Classical
noncomputable section
namespace bvi_inline
open HOL bvi backend_common

/- HOL4: bvi_mk_tick n e = FUNPOW bvi$Tick n e -/
def bvi_mk_tick : Nat → exp → exp
  | 0, e => e
  | n+1, e => .Tick (bvi_mk_tick n e)

/- HOL4: (canonical_wrapper name arity
     (bvi$LetCall rets ticks worker args (bvi$Op (BlockOp (Cons tag)) rvs)) ⇔
     worker ≠ name ∧ args = GENLIST bvi$Var arity ∧
     rvs = REVERSE (GENLIST bvi$Var rets)) ∧ (canonical_wrapper name arity _ ⇔ F) -/
def canonical_wrapper (name arity : Nat) : exp → Prop
  | .LetCall rets _ worker args (.Op (.BlockOp (.Cons _)) rvs) =>
      worker ≠ name ∧ args = List.ofFn (n := arity) (fun i => .Var i) ∧
        rvs = (List.ofFn (n := rets) (fun i => .Var i)).reverse
  | _ => False

/- HOL4: wrapper_ok name arity body ⇔ canonical_wrapper name arity body -/
def wrapper_ok (name arity : Nat) (body : exp) : Prop := canonical_wrapper name arity body

mutual
/- HOL4: (inline_exp cs (bvi$Var n) = bvi$Var n) ∧
  (inline_exp cs (bvi$If x y z) = bvi$If (inline_exp cs x) (inline_exp cs y) (inline_exp cs z)) ∧
  (inline_exp cs (bvi$Let xs y) = bvi$Let (inline_exps cs xs) (inline_exp cs y)) ∧
  (inline_exp cs (bvi$Raise x) = bvi$Raise (inline_exp cs x)) ∧
  (inline_exp cs (bvi$Tick x) = bvi$Tick (inline_exp cs x)) ∧
  (inline_exp cs (bvi$Call ticks dest xs handler) =
     let xs = inline_exps cs xs in case handler of
     | SOME h => bvi$Call ticks dest xs (SOME (inline_exp cs h))
     | NONE => case dest of | NONE => bvi$Call ticks NONE xs NONE
       | SOME name => case lookup name cs of | NONE => bvi$Call ticks (SOME name) xs NONE
         | SOME (arity,body) => if LENGTH xs = arity then bvi$Let xs (bvi_mk_tick (SUC ticks) body)
           else bvi$Call ticks (SOME name) xs NONE) ∧
  (inline_exp cs (bvi$Force loc n) = bvi$Force loc n) ∧
  (inline_exp cs (bvi$Op op xs) = bvi$Op op (inline_exps cs xs)) ∧
  (inline_exp cs (bvi$LetCall rets ticks dest xs y) = bvi$LetCall rets ticks dest (inline_exps cs xs) (inline_exp cs y)) ∧
  (inline_exp cs (bvi$Return xs) = bvi$Return (inline_exps cs xs)) -/
def inline_exp (cs : HOL.num_map (Nat × exp)) : exp → exp
  | .Var n => .Var n
  | .If x y z => .If (inline_exp cs x) (inline_exp cs y) (inline_exp cs z)
  | .Let xs y => .Let (inline_exps cs xs) (inline_exp cs y)
  | .Raise x => .Raise (inline_exp cs x)
  | .Tick x => .Tick (inline_exp cs x)
  | .Call ticks dest xs handler =>
      let xs' := inline_exps cs xs
      match handler with
      | some h => .Call ticks dest xs' (some (inline_exp cs h))
      | none =>
          match dest with
          | none => .Call ticks none xs' none
          | some name =>
              match sptree.lookup name cs with
              | none => .Call ticks (some name) xs' none
              | some (arity, body) =>
                  if xs'.length = arity then .Let xs' (bvi_mk_tick (ticks + 1) body)
                  else .Call ticks (some name) xs' none
  | .Force loc n => .Force loc n
  | .Op op xs => .Op op (inline_exps cs xs)
  | .LetCall rets ticks dest xs y => .LetCall rets ticks dest (inline_exps cs xs) (inline_exp cs y)
  | .Return xs => .Return (inline_exps cs xs)
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega

/- HOL4: (inline_exps cs [] = []) ∧ (inline_exps cs (x::xs) = inline_exp cs x :: inline_exps cs xs) -/
def inline_exps (cs : HOL.num_map (Nat × exp)) : List exp → List exp
  | [] => []
  | x :: xs => inline_exp cs x :: inline_exps cs xs
termination_by xs => sizeOf xs
decreasing_by all_goals simp_wf <;> omega
end

/- HOL4: (inline_all cs [] = (cs,[])) ∧
  (inline_all cs ((name,arity,body,md)::prog) =
     let body = inline_exp cs body in
     let cs1 = if wrapper_ok name arity body then insert name (arity,body) cs else cs in
     let (cs2,prog2) = inline_all cs1 prog in (cs2,(name,arity,body,md)::prog2)) -/
def inline_all {α : Type} (cs : HOL.num_map (Nat × exp)) : List (Nat × Nat × exp × α) →
    HOL.num_map (Nat × exp) × List (Nat × Nat × exp × α)
  | [] => (cs, [])
  | (name,arity,body,md) :: prog =>
      let body' := inline_exp cs body
      let cs1 := if wrapper_ok name arity body' then sptree.insert name (arity,body') cs else cs
      let (cs2, prog2) := inline_all cs1 prog
      (cs2, (name,arity,body',md) :: prog2)
termination_by prog => sizeOf prog
decreasing_by simp_wf <;> omega

mutual
/- HOL4: (remove_ticks_exp (bvi$Var n) = bvi$Var n) ∧
  (remove_ticks_exp (bvi$If x y z) = bvi$If (remove_ticks_exp x) (remove_ticks_exp y) (remove_ticks_exp z)) ∧
  (remove_ticks_exp (bvi$Let xs y) = bvi$Let (remove_ticks_exps xs) (remove_ticks_exp y)) ∧
  (remove_ticks_exp (bvi$Raise x) = bvi$Raise (remove_ticks_exp x)) ∧
  (remove_ticks_exp (bvi$Tick x) = remove_ticks_exp x) ∧
  (remove_ticks_exp (bvi$Call ticks dest xs handler) = bvi$Call 0 dest (remove_ticks_exps xs) (OPTION_MAP remove_ticks_exp handler)) ∧
  (remove_ticks_exp (bvi$Force loc n) = bvi$Force loc n) ∧
  (remove_ticks_exp (bvi$Op op xs) = bvi$Op op (remove_ticks_exps xs)) ∧
  (remove_ticks_exp (bvi$LetCall rets ticks dest xs y) = bvi$LetCall rets 0 dest (remove_ticks_exps xs) (remove_ticks_exp y)) ∧
  (remove_ticks_exp (bvi$Return xs) = bvi$Return (remove_ticks_exps xs)) -/
def remove_ticks_exp : exp → exp
  | .Var n => .Var n
  | .If x y z => .If (remove_ticks_exp x) (remove_ticks_exp y) (remove_ticks_exp z)
  | .Let xs y => .Let (remove_ticks_exps xs) (remove_ticks_exp y)
  | .Raise x => .Raise (remove_ticks_exp x)
  | .Tick x => remove_ticks_exp x
  | .Call _ dest xs handler =>
      .Call 0 dest (remove_ticks_exps xs)
        (match handler with | none => none | some h => some (remove_ticks_exp h))
  | .Force loc n => .Force loc n
  | .Op op xs => .Op op (remove_ticks_exps xs)
  | .LetCall rets _ dest xs y => .LetCall rets 0 dest (remove_ticks_exps xs) (remove_ticks_exp y)
  | .Return xs => .Return (remove_ticks_exps xs)
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega

/- HOL4: (remove_ticks_exps [] = []) ∧
  (remove_ticks_exps (x::xs) = remove_ticks_exp x :: remove_ticks_exps xs) -/
def remove_ticks_exps : List exp → List exp
  | [] => []
  | x :: xs => remove_ticks_exp x :: remove_ticks_exps xs
termination_by xs => sizeOf xs
decreasing_by all_goals simp_wf <;> omega
end

/- HOL4: compile_inc cs prog = let (cs1,prog1) = inline_all cs prog in
      (cs1,MAP (λ(name,arity,body,md). (name,arity,remove_ticks_exp body,md)) prog1) -/
def compile_inc {α : Type} (cs : HOL.num_map (Nat × exp)) (prog : List (Nat × Nat × exp × α)) :=
  let r := inline_all cs prog
  (r.1, r.2.map (fun (name,arity,body,md) => (name,arity,remove_ticks_exp body,md)))

/- HOL4: compile_prog prog = compile_inc LN prog -/
def compile_prog {α : Type} (prog : List (Nat × Nat × exp × α)) := compile_inc LN prog

/- HOL4: bvi_mk_tick n e = if n = 0 then e else bvi$Tick (bvi_mk_tick (n − 1) e) -/
theorem bvi_mk_tick_eq (n : Nat) (e : exp) :
    bvi_mk_tick n e = if n = 0 then e else .Tick (bvi_mk_tick (n - 1) e) := by
  cases n <;> simp [bvi_mk_tick]

/- HOL4: wrapper_ok 10 3 (LetCall 4 0 11 (GENLIST Var 3) (Op (BlockOp (Cons 7)) (REVERSE (GENLIST Var 4)))) -/
theorem canonical_four_result_wrapper :
    wrapper_ok 10 3 (.LetCall 4 0 11 [.Var 0, .Var 1, .Var 2]
      (.Op (.BlockOp (.Cons 7)) [.Var 3, .Var 2, .Var 1, .Var 0])) := by
  simp [wrapper_ok, canonical_wrapper]

/- HOL4: ¬wrapper_ok 10 3 (LetCall 4 0 10 (GENLIST Var 3) (Op (BlockOp (Cons 7)) (GENLIST Var 4))) ∧
  ¬wrapper_ok 10 3 (LetCall 4 0 11 [Var 0; Var 2; Var 1] (Op (BlockOp (Cons 7)) (GENLIST Var 4))) ∧
  ¬wrapper_ok 10 3 (LetCall 4 0 11 (GENLIST Var 3) (Op (BlockOp (Cons 7)) [Var 0; Var 1; Var 2])) ∧
  ¬wrapper_ok 10 3 (Return (GENLIST Var 3)) -/
theorem malformed_wrappers_rejected :
    ¬ wrapper_ok 10 3 (.LetCall 4 0 10 [.Var 0, .Var 1, .Var 2] (.Op (.BlockOp (.Cons 7)) [.Var 0, .Var 1, .Var 2, .Var 3])) ∧
    ¬ wrapper_ok 10 3 (.LetCall 4 0 11 [.Var 0, .Var 2, .Var 1] (.Op (.BlockOp (.Cons 7)) [.Var 0, .Var 1, .Var 2, .Var 3])) ∧
    ¬ wrapper_ok 10 3 (.LetCall 4 0 11 [.Var 0, .Var 1, .Var 2] (.Op (.BlockOp (.Cons 7)) [.Var 0, .Var 1, .Var 2])) ∧
    ¬ wrapper_ok 10 3 (.Return [.Var 0, .Var 1, .Var 2]) := by
  simp [wrapper_ok, canonical_wrapper]

/- HOL4: inline_exp (insert 10 (3,LetCall 4 0 11 (GENLIST Var 3) (Op (BlockOp (Cons 7)) (GENLIST Var 4))) LN)
    (Call 2 (SOME 10) [Var 4; Var 5; Var 6] NONE) =
      Let [Var 4; Var 5; Var 6] (bvi_mk_tick 3 (LetCall 4 0 11 (GENLIST Var 3) (Op (BlockOp (Cons 7)) (GENLIST Var 4)))) ∧
  inline_exp (insert 10 (3,LetCall 4 0 11 (GENLIST Var 3) (Op (BlockOp (Cons 7)) (GENLIST Var 4))) LN)
    (Call 2 (SOME 10) [Var 4; Var 5; Var 6] (SOME (Var 0))) = Call 2 (SOME 10) [Var 4; Var 5; Var 6] (SOME (Var 0)) ∧
  inline_exp (insert 10 (3,LetCall 4 0 11 (GENLIST Var 3) (Op (BlockOp (Cons 7)) (GENLIST Var 4))) LN)
    (LetCall 1 2 10 [Var 4; Var 5; Var 6] (Return [Var 0])) = LetCall 1 2 10 [Var 4; Var 5; Var 6] (Return [Var 0]) -/
theorem inline_boundary_examples :
    inline_exp (sptree.insert 10 (3, .LetCall 4 0 11 [.Var 0, .Var 1, .Var 2]
      (.Op (.BlockOp (.Cons 7)) [.Var 0, .Var 1, .Var 2, .Var 3])) LN)
      (.Call 2 (some 10) [.Var 4, .Var 5, .Var 6] none) =
      .Let [.Var 4, .Var 5, .Var 6] (bvi_mk_tick 3 (.LetCall 4 0 11 [.Var 0, .Var 1, .Var 2]
        (.Op (.BlockOp (.Cons 7)) [.Var 0, .Var 1, .Var 2, .Var 3]))) ∧
    inline_exp (sptree.insert 10 (3, .LetCall 4 0 11 [.Var 0, .Var 1, .Var 2]
      (.Op (.BlockOp (.Cons 7)) [.Var 0, .Var 1, .Var 2, .Var 3])) LN)
      (.Call 2 (some 10) [.Var 4, .Var 5, .Var 6] (some (.Var 0))) =
      .Call 2 (some 10) [.Var 4, .Var 5, .Var 6] (some (.Var 0)) ∧
    inline_exp (sptree.insert 10 (3, .LetCall 4 0 11 [.Var 0, .Var 1, .Var 2]
      (.Op (.BlockOp (.Cons 7)) [.Var 0, .Var 1, .Var 2, .Var 3])) LN)
      (.LetCall 1 2 10 [.Var 4, .Var 5, .Var 6] (.Return [.Var 0])) =
      .LetCall 1 2 10 [.Var 4, .Var 5, .Var 6] (.Return [.Var 0]) := by
  simp [inline_exp, inline_exps, bvi_mk_tick, sptree.insert, sptree.lookup, HOL.EVEN]

/- HOL4: remove_ticks_exp (Tick (Call 2 (SOME 10) [Tick (Var 0)] (SOME (LetCall 1 3 11 [Tick (Var 1)] (Return [Var 0]))))) =
    Call 0 (SOME 10) [Var 0] (SOME (LetCall 1 0 11 [Var 1] (Return [Var 0]))) -/
theorem final_tick_cleanup_example :
    remove_ticks_exp (.Tick (.Call 2 (some 10) [.Tick (.Var 0)] (some (.LetCall 1 3 11 [.Tick (.Var 1)] (.Return [.Var 0]))))) =
      .Call 0 (some 10) [.Var 0] (some (.LetCall 1 0 11 [.Var 1] (.Return [.Var 0]))) := by
  simp [remove_ticks_exp, remove_ticks_exps]

end bvi_inline
