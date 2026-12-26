import CakeML.Compiler.Backend.Bvi
import CakeML.Misc.Misc

open Classical
noncomputable section
namespace bvi_let
open HOL bvi misc

namespace Aux
theorem sizeOf_front_lt {α : Type} (xs : List α) (h : xs ≠ []) : sizeOf (HOL.FRONT xs) < sizeOf xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => simp [HOL.FRONT]
    | cons y ys =>
      have := sizeOf_front_lt (y :: ys) (by simp)
      change sizeOf (x :: HOL.FRONT (y :: ys)) < sizeOf (x :: y :: ys)
      simp at *
      omega
theorem sizeOf_last_lt {α : Type} [Nonempty α] (xs : List α) (h : xs ≠ []) : sizeOf (HOL.LAST xs) < sizeOf xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => simp [HOL.LAST]
    | cons y ys =>
      have := sizeOf_last_lt (y :: ys) (by simp)
      change sizeOf (HOL.LAST (y :: ys)) < sizeOf (x :: y :: ys)
      exact Nat.lt_trans this (by simp)
theorem sizeOf_last_lt_exp (xs : List bvi.exp) (h : xs ≠ []) :
    @sizeOf bvi.exp bvi.exp._sizeOf_inst (HOL.LAST xs) < sizeOf xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => change @sizeOf bvi.exp bvi.exp._sizeOf_inst x < 1 + sizeOf x + 1; omega
    | cons y ys =>
      have hh := sizeOf_last_lt_exp (y :: ys) (by simp)
      change @sizeOf bvi.exp bvi.exp._sizeOf_inst (HOL.LAST (y :: ys)) < sizeOf (x :: y :: ys)
      apply Nat.lt_trans hh
      simp
      omega
theorem sizeOf_front_lt_exp (xs : List bvi.exp) (h : xs ≠ []) :
    @sizeOf (List bvi.exp) (@List._sizeOf_inst bvi.exp bvi.exp._sizeOf_inst) (HOL.FRONT xs) <
      @sizeOf (List bvi.exp) (@List._sizeOf_inst bvi.exp bvi.exp._sizeOf_inst) xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => simp [HOL.FRONT]; omega
    | cons y ys =>
      have hh := sizeOf_front_lt_exp (y :: ys) (by simp)
      change @sizeOf (List bvi.exp) (@List._sizeOf_inst bvi.exp bvi.exp._sizeOf_inst)
        (x :: HOL.FRONT (y :: ys)) <
        @sizeOf (List bvi.exp) (@List._sizeOf_inst bvi.exp bvi.exp._sizeOf_inst) (x :: y :: ys)
      simp at *
      omega
end Aux
/- HOL4: (extract ((Var n):bvi$exp) ys = n + LENGTH ys + 1) /\ (extract _ _ = 0) -/
def extract {α : Type} (x : bvi.exp) (ys : List α) : Nat := match x with | .Var n => n + ys.length + 1 | _ => 0
/- HOL4: (extract_list [] = []) /\ (extract_list (x::xs) = extract x xs :: extract_list xs) -/
def extract_list : List bvi.exp → List Nat
  | [] => [] | x::xs => extract x xs :: extract_list xs
/- HOL4: (delete_var ((Var n):bvi$exp) = Op (IntOp (Const 0)) []) /\ (delete_var x = x) -/
def delete_var : bvi.exp → bvi.exp
  | .Var _ => .Op (.IntOp (.Const 0)) [] | x => x
mutual
/- HOL4: (compile_sing env d ((Var v):bvi$exp) =
     case LLOOKUP env v of | SOME n => Var (v + n) | _ => Var (v + d)) /\
  (compile_sing env d (If x1 x2 x3) = If (compile_sing env d x1) (compile_sing env d x2) (compile_sing env d x3)) /\
  (compile_sing env d (Let xs x2) = let l = LENGTH xs in
    if l = 0 then compile_sing env d x2 else let k = l-1 in if x2 = Var k then
      let ys = compile_list env d (BUTLAST xs) in Let ys (compile_sing (MAP ((+)k) env) (d+k) (LAST xs))
    else let ys = compile_list env d xs in Let (MAP delete_var ys) (compile_sing (extract_list ys ++ env) d x2)) /\
  (compile_sing env d (Raise x1) = Raise (compile_sing env d x1)) /\
  (compile_sing env d (Op op xs) = Op op (compile_list env d xs)) /\
  (compile_sing env d (Tick x) = Tick (compile_sing env d x)) /\
  (compile_sing env d (Force loc v) = case LLOOKUP env v of | SOME n => Force loc (v+n) | _ => Force loc (v+d)) /\
  (compile_sing env d (Call t dest xs h) = Call t dest (compile_list env d xs)
    (case h of NONE => NONE | SOME e => SOME (compile_sing (0::env) d e))) /\
  (compile_sing env d (Return xs) = Return (compile_list env d xs)) /\
  (compile_sing env d (LetCall rets t dest xs y) = LetCall rets t dest (compile_list env d xs)
    (compile_sing (REPLICATE rets 0 ++ env) d y)) -/
def compile_sing (env : List Nat) (d : Nat) : bvi.exp → bvi.exp
  | .Var v => match LLOOKUP env v with | some n => .Var (v+n) | none => .Var (v+d)
  | .If x1 x2 x3 => .If (compile_sing env d x1) (compile_sing env d x2) (compile_sing env d x3)
  | .Let xs x2 =>
      let l := xs.length
      if l = 0 then compile_sing env d x2 else
        let k := l - 1
        if x2 = .Var k then
          let ys := compile_list env d (HOL.FRONT xs)
          .Let ys (compile_sing (env.map (fun n => n+k)) (d+k) (HOL.LAST xs))
        else
          let ys := compile_list env d xs
          .Let (ys.map delete_var) (compile_sing (extract_list ys ++ env) d x2)
  | .Raise x => .Raise (compile_sing env d x)
  | .Op op xs => .Op op (compile_list env d xs)
  | .Tick x => .Tick (compile_sing env d x)
  | .Force loc v => match LLOOKUP env v with | some n => .Force loc (v+n) | none => .Force loc (v+d)
  | .Call t dest xs h =>
      .Call t dest (compile_list env d xs)
        (match h with | none => none | some e => some (compile_sing (0::env) d e))
  | .Return xs => .Return (compile_list env d xs)
  | .LetCall rets t dest xs y =>
      .LetCall rets t dest (compile_list env d xs) (compile_sing (List.replicate rets 0 ++ env) d y)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    have hxs : xs ≠ [] := by
      intro hx
      subst xs
      have hl0 : l = 0 := rfl
      contradiction
    have hf := Aux.sizeOf_front_lt_exp xs hxs
    have hl := Aux.sizeOf_last_lt_exp xs hxs
    first
    | (change sizeOf (FRONT xs) < 1 + sizeOf xs + sizeOf x2
       have h2 : sizeOf xs < 1 + sizeOf xs + sizeOf x2 := by omega
       exact Nat.lt_trans hf h2)
    | (change sizeOf (LAST xs) < 1 + sizeOf xs + sizeOf x2
       have h2 : sizeOf xs < 1 + sizeOf xs + sizeOf x2 := by omega
       exact Nat.lt_trans hl h2)

/- HOL4: (compile_list env d [] = []) /\
  (compile_list env d (x::xs) = compile_sing env d x :: compile_list env d xs) -/
def compile_list (env : List Nat) (d : Nat) : List bvi.exp → List bvi.exp
  | [] => []
  | x :: xs => compile_sing env d x :: compile_list env d xs
termination_by xs => sizeOf xs
decreasing_by all_goals simp_wf <;> omega
end

/- HOL4: (∀n d e. compile n d [e] = [compile_sing n d e]) ∧
  (∀n d e. compile_list n d e = compile n d e) -/
def compile (env : List Nat) (d : Nat) (xs : List bvi.exp) : List bvi.exp := compile_list env d xs
/- HOL4: compile_exp x = case compile [] 0 [x] of (y::_) => y | _ => Var 0 -/
def compile_exp (x : bvi.exp) := (compile [] 0 [x]).headD (.Var 0)

/- HOL4: (∀n d e. compile n d [e] = [compile_sing n d e]) ∧
  (∀n d e. compile_list n d e = compile n d e) -/
theorem compile_sing_thm :
    (∀ n d e, compile n d [e] = [compile_sing n d e]) ∧
    (∀ n d e, compile_list n d e = compile n d e) := by
  constructor
  · intro n d e
    simp [compile, compile_list]
  · intro n d e
    rfl

/- HOL4: ∀n d xs. LENGTH (compile n d xs) = LENGTH xs -/
theorem compile_length : ∀ n d xs, (compile n d xs).length = xs.length := by
  intro n d xs
  change (compile_list n d xs).length = xs.length
  induction xs with
  | nil => simp [compile_list]
  | cons x xs ih => simp [compile_list, ih]

/- HOL4: [HD (compile n d [x])] = compile n d [x] -/
theorem compile_HD_SING : [HOL.HD (compile n d [x])] = compile n d [x] := by
  simp [compile, compile_list, HOL.HD]

/- HOL4: ∀x. compile_exp x = compile_sing [] 0 x -/
theorem compile_exp_eq : ∀ x, compile_exp x = compile_sing [] 0 x := by
  intro x
  simp [compile_exp, compile, compile_list]
end bvi_let
