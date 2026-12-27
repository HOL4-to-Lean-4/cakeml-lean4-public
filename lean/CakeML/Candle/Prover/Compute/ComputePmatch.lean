import CakeML.Candle.Prover.Compute.ComputeEval
import CakeML.Prelude.M16Library
import CakeML.Prelude.PatternMatches

noncomputable section
open Classical
set_option linter.unusedVariables false

open HOL
namespace Aux.M16PartY

theorem pickEq {α : Type} (x : α) : option_some (fun y => y = x) = some x := by
  unfold option_some
  split
  next h =>
    congr 1
    exact Classical.epsilon_spec (p := fun y => y = x) h
  next h => exact False.elim (h ⟨x, rfl⟩)

theorem pickFalse {α : Type} : option_some (fun _ : α => False) = none := by
  simp [option_some]

theorem pairEq {α β : Type} (p : α × β) (x : α) (y : β) :
    (p.1 = x ∧ p.2 = y) = (p = (x, y)) := by
  cases p
  simp

theorem rowCond {α β : Type} (p : α → β) (g : α → Prop) (v : β) :
    PMATCH_ROW_COND p g v = fun x => p x = v ∧ g x := rfl

end Aux.M16PartY
open Aux.M16PartY

namespace compute_pmatch
open HOL
open compute_eval (dest_binary dest_num dest_numeral dest_numeral_opt do_arith do_reln)
open compute_syntax (compute_exp)
open holKernel (hol_exn hol_refs raise_Failure)
open holSyntax (Comb Const Tyapp term type)
open ml_monadBase (exc st_ex_return)
open mlstring (implode mlstring)

/- HOL4: ∀tm.
    dest_num tm =
    PMATCH tm
      [PMATCH_ROW (λ(n,t). Const n t) (λ(n,t). T) (λ(n,t). if tm = _0 then SOME 0 else NONE);
       PMATCH_ROW (λ(nm,t,r). Comb (Const nm t) r) (λ(nm,t,r). T)
         (λ(nm,t,r).
            case dest_num r of
              NONE => NONE
            | SOME n =>
              if Const nm t = _BIT0_TM then SOME (2 * n) else if Const nm t = _BIT1_TM then SOME (2 * n + 1) else NONE);
       PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. NONE)] -/
theorem dest_num_PMATCH (tm : term) :
    dest_num tm =
      PMATCH tm
        [PMATCH_ROW (fun (n, t) => Const n t) (fun (_, _) => True) fun (_, _) =>
            if tm = Const (implode (lit "_0")) (Tyapp (implode (lit "num")) []) then some 0 else none,
          PMATCH_ROW (fun (nm, (t, r)) => Comb (Const nm t) r) (fun (_, (_, _)) => True) fun (nm, (t, r)) =>
            match dest_num r with
            | none => none
            | some n =>
              if
                  Const nm t =
                    Const (implode (lit "BIT0"))
                      (Tyapp (implode (lit "fun")) [Tyapp (implode (lit "num")) [], Tyapp (implode (lit "num")) []]) then
                some (2 * n)
              else
                if
                    Const nm t =
                      Const (implode (lit "BIT1"))
                        (Tyapp (implode (lit "fun"))
                          [Tyapp (implode (lit "num")) [], Tyapp (implode (lit "num")) []]) then
                  some (2 * n + 1)
                else none,
          PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => none] := by
  cases tm
  case' Comb f r => cases f
  all_goals simp only [PMATCH, PMATCH_ROW, rowCond, pickFalse, pickEq, pairEq,
    term.Const.injEq, term.Comb.injEq, and_assoc, and_true, false_and, reduceCtorEq,
    Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
  all_goals try simp only [← term.Const.injEq]
  all_goals try rfl
  all_goals rw [dest_num]; cases dest_num r <;> rfl

/- HOL4: ∀tm.
    dest_numeral tm =
    PMATCH tm
      [PMATCH_ROW (λ(n,t,r). Comb (Const n t) r) (λ(n,t,r). T)
         (λ(n',t,r).
            if Const n' t = _NUMERAL_TM then
              case dest_num r of NONE => raise_Failure «dest_numeral» | SOME n => st_ex_return n
            else raise_Failure «dest_numeral»); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. raise_Failure «dest_numeral»)] -/
theorem dest_numeral_PMATCH (tm : term) :
    dest_numeral tm =
      PMATCH tm
        [PMATCH_ROW (fun (n, (t, r)) => Comb (Const n t) r) (fun (_, (_, _)) => True) fun (n', (t, r)) =>
            if
                Const n' t =
                  Const (implode (lit "NUMERAL"))
                    (Tyapp (implode (lit "fun")) [Tyapp (implode (lit "num")) [], Tyapp (implode (lit "num")) []]) then
              match dest_num r with
              | none => raise_Failure (implode (lit "dest_numeral"))
              | some n => st_ex_return n
            else raise_Failure (implode (lit "dest_numeral")),
          PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => raise_Failure (implode (lit "dest_numeral"))] := by
  cases tm
  case' Comb f r => cases f
  all_goals simp only [PMATCH, PMATCH_ROW, rowCond, pickFalse, pickEq, pairEq,
    term.Const.injEq, term.Comb.injEq, and_assoc, and_true, false_and, reduceCtorEq,
    Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
  all_goals try simp only [← term.Const.injEq]
  all_goals try rfl
  all_goals rw [dest_numeral]; cases dest_num r <;> rfl

/- HOL4: ∀tm' tm.
    dest_binary tm' tm =
    PMATCH tm
      [PMATCH_ROW (λ(n,t,l,r). Comb (Comb (Const n t) l) r) (λ(n,t,l,r). T)
         (λ(n,t,l,r). if tm' = Const n t then st_ex_return (l,r) else raise_Failure «dest_binary»);
       PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. raise_Failure «dest_binary»)] -/
theorem dest_binary_PMATCH (tm' : term) (tm : term) :
    dest_binary tm' tm =
      PMATCH tm
        [PMATCH_ROW (fun (n, (t, (l, r))) => Comb (Comb (Const n t) l) r) (fun (_, (_, (_, _))) => True)
            fun (n, (t, (l, r))) =>
            if tm' = Const n t then st_ex_return (l, r) else raise_Failure (implode (lit "dest_binary")),
          PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => raise_Failure (implode (lit "dest_binary"))] := by
  cases tm
  case' Comb f r =>
    cases f
    case' Comb g l => cases g
  all_goals simp only [PMATCH, PMATCH_ROW, rowCond, pickFalse, pickEq, pairEq,
    term.Const.injEq, term.Comb.injEq, and_assoc, and_true, false_and, reduceCtorEq,
    Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
  all_goals rfl

/- HOL4: ∀tm.
    dest_numeral_opt tm =
    PMATCH tm
      [PMATCH_ROW (λ(n,t,r). Comb (Const n t) r) (λ(n,t,r). T)
         (λ(n',t,r). if Const n' t = _NUMERAL_TM then case dest_num r of NONE => NONE | SOME n => SOME n else NONE);
       PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. NONE)] -/
theorem dest_numeral_opt_PMATCH (tm : term) :
    dest_numeral_opt tm =
      PMATCH tm
        [PMATCH_ROW (fun (n, (t, r)) => Comb (Const n t) r) (fun (_, (_, _)) => True) fun (n', (t, r)) =>
            if
                Const n' t =
                  Const (implode (lit "NUMERAL"))
                    (Tyapp (implode (lit "fun")) [Tyapp (implode (lit "num")) [], Tyapp (implode (lit "num")) []]) then
              match dest_num r with
              | none => none
              | some n => some n
            else none,
          PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => none] := by
  cases tm
  case' Comb f r => cases f
  all_goals simp only [PMATCH, PMATCH_ROW, rowCond, pickFalse, pickEq, pairEq,
    term.Const.injEq, term.Comb.injEq, and_assoc, and_true, false_and, reduceCtorEq,
    Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
  all_goals try simp only [← term.Const.injEq]
  all_goals try rfl
  all_goals rw [dest_numeral_opt]; cases dest_num r <;> rfl

/- HOL4: ∀t1 t2.
    do_arith op t1 t2 =
    PMATCH t1
      [PMATCH_ROW (λn. Num n) (λn. T)
         (λn.
            PMATCH t2
              [PMATCH_ROW (λm. Num m) (λm. T) (λm. st_ex_return (Num (op n m)));
               PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. st_ex_return (Num (op n 0)))]);
       PMATCH_ROW (λ_0. _0) (λ_0. T)
         (λ_0.
            PMATCH t2
              [PMATCH_ROW (λm. Num m) (λm. T) (λm. st_ex_return (Num (op 0 m)));
               PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. st_ex_return (Num 0))])] -/
theorem do_arith_PMATCH {α β : Type} [Nonempty α] (op : Nat → Nat → Nat) (t1 : compute_exp) (t2 : compute_exp) :
    (do_arith op t1 t2 : ml_monadBase.M α compute_exp β) =
      PMATCH t1
        [PMATCH_ROW (fun n => compute_syntax.Num n) (fun n => True) fun n =>
            PMATCH t2
              [PMATCH_ROW (fun m => compute_syntax.Num m) (fun m => True) fun m =>
                  st_ex_return (compute_syntax.Num (op n m)),
                PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => st_ex_return (compute_syntax.Num (op n 0))],
          PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 =>
            PMATCH t2
              [PMATCH_ROW (fun m => compute_syntax.Num m) (fun m => True) fun m =>
                  st_ex_return (compute_syntax.Num (op 0 m)),
                PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => st_ex_return (compute_syntax.Num 0)]] := by
  cases t1 <;> cases t2 <;>
    simp only [do_arith, PMATCH, PMATCH_ROW, rowCond, reduceCtorEq, pickFalse, pickEq, compute_syntax.compute_exp.Num.injEq, and_true, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]

/- HOL4: ∀t1 t2.
    do_reln op t1 t2 =
    PMATCH t1
      [PMATCH_ROW (λn. Num n) (λn. T)
         (λn.
            PMATCH t2
              [PMATCH_ROW (λm. Num m) (λm. T) (λm. st_ex_return (Num (if op n m then SUC 0 else 0)));
               PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. st_ex_return (Num 0))]);
       PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. st_ex_return (Num 0))] -/
theorem do_reln_PMATCH {α β : Type} [Nonempty α] (op : Nat → Nat → Prop) (t1 : compute_exp) (t2 : compute_exp) :
    (do_reln op t1 t2 : ml_monadBase.M α compute_exp β) =
      PMATCH t1
        [PMATCH_ROW (fun n => compute_syntax.Num n) (fun n => True) fun n =>
            PMATCH t2
              [PMATCH_ROW (fun m => compute_syntax.Num m) (fun m => True) fun m =>
                  st_ex_return (compute_syntax.Num (if op n m then Nat.succ 0 else 0)),
                PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => st_ex_return (compute_syntax.Num 0)],
          PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => st_ex_return (compute_syntax.Num 0)] := by
  cases t1 <;> cases t2 <;>
    simp only [do_reln, PMATCH, PMATCH_ROW, rowCond, reduceCtorEq, pickFalse, pickEq, compute_syntax.compute_exp.Num.injEq, and_true, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]

end compute_pmatch
