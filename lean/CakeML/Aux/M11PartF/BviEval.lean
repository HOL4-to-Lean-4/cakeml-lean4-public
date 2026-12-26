import CakeML.Compiler.Backend.Semantics.BviSem
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Aux.PartA.Basic

/-! Clock facts and evaluation equations of the BVI evaluator, proved from its definition. -/
open Classical
noncomputable section
namespace Aux.M11PartF
open HOL bvi bviSem
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {κ φ : Type}

theorem do_app_aux_clock {op : closLang.op} {vs : List bvlSem.v} {s t : bviSem.state κ φ} {x : bvlSem.v}
    (h : do_app_aux op vs s = some (some (x,t))) : t.clock = s.clock := by
  unfold do_app_aux at h
  dsimp +zetaHave only at h
  repeat' first
    | (solve |
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨_,rfl⟩ := h
        rfl)
    | (solve |
        simp only [Option.map_eq_some_iff,Option.some.injEq,Prod.mk.injEq,Prod.exists] at h
        grind)
    | contradiction
    | split at h

theorem do_app_clock {op : closLang.op} {vs : List bvlSem.v} {s t : bviSem.state κ φ} {x : bvlSem.v}
    (h : bviSem.do_app op vs s = Rval (x,t)) : t.clock = s.clock := by
  unfold bviSem.do_app at h
  split at h
  · unfold bviSem.do_install at h
    dsimp +zetaHave only at h
    repeat' first
      | (solve |
          simp only [semanticPrimitives.result.Rval.injEq,Prod.mk.injEq] at h
          obtain ⟨_,rfl⟩ := h
          rfl)
      | contradiction
      | split at h
  · split at h
    · contradiction
    · rename_i ha
      simp only [semanticPrimitives.result.Rval.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact do_app_aux_clock ha
    · split at h <;> try contradiction
      rename_i hb
      simp only [semanticPrimitives.result.Rval.injEq,Prod.mk.injEq] at h
      obtain ⟨_,rfl⟩ := h
      exact (bvlSem.do_app_const _ _ _ _ _ hb).1

theorem eval_clock (p : List bvi.exp × List bvlSem.v × bviSem.state κ φ) :
    ∀ res t, bviSem.evaluate p = (res,t) → t.clock ≤ p.2.2.clock := by
  fun_induction bviSem.evaluate p
  all_goals intro res t he
  all_goals try grind (splits := 12) only [bviSem.Aux.clock_bound,do_app_clock,bviSem.dec_clock]

theorem fix_eval (s : bviSem.state κ φ) (xs : List bvi.exp) (env : List bvlSem.v) :
    bviSem.fix_clock s (bviSem.evaluate (xs,env,s)) = bviSem.evaluate (xs,env,s) := by
  have h := eval_clock (xs,env,s) _ _ rfl
  simp only [bviSem.fix_clock]
  rw [Nat.min_eq_right h]

theorem ev_nil (s : bviSem.state κ φ) (env : List bvlSem.v) :
    bviSem.evaluate ([],env,s) = (Rval [],s) := by rw [bviSem.evaluate]

theorem ev_cons (x y : bvi.exp) (xs : List bvi.exp) (s : bviSem.state κ φ) (env : List bvlSem.v) :
    bviSem.evaluate (x::y::xs,env,s) =
      match bviSem.evaluate ([x],env,s) with
      | (.Rval v1,s1) =>
        match bviSem.evaluate (y::xs,env,s1) with
        | (.Rval vs,s2) => (Rval (HD v1::vs),s2)
        | res => res
      | res => res := by
  rw [bviSem.evaluate]
  split <;> rename_i he <;> rw [fix_eval] at he <;>
    first | (rw [he]; rfl) | (split <;> simp_all)
  all_goals apply fix_eval

theorem ev_var (n : Nat) (s : bviSem.state κ φ) (env : List bvlSem.v) :
    bviSem.evaluate ([.Var n],env,s) =
      if n < env.length then (Rval [EL n env],s) else (Rerr (Rabort Rtype_error),s) := by
  rw [bviSem.evaluate]

theorem ev_let (xs : List bvi.exp) (x : bvi.exp) (s : bviSem.state κ φ) (env : List bvlSem.v) :
    bviSem.evaluate ([.Let xs x],env,s) =
      match bviSem.evaluate (xs,env,s) with
      | (.Rval vs,s1) => bviSem.evaluate ([x],vs ++ env,s1)
      | res => res := by
  rw [bviSem.evaluate]
  split <;> rename_i he <;> rw [fix_eval] at he <;>
    first | rw [he] | (split <;> simp_all)
  all_goals apply fix_eval

theorem ev_op (op : closLang.op) (xs : List bvi.exp) (s : bviSem.state κ φ) (env : List bvlSem.v) :
    bviSem.evaluate ([.Op op xs],env,s) =
      match bviSem.evaluate (xs,env,s) with
      | (.Rval vs,s') =>
        match bviSem.do_app op vs.reverse s' with
        | .Rval (v,s'') => (Rval [v],s'')
        | .Rerr e => (Rerr e,s')
      | res => res := by
  rw [bviSem.evaluate]
  split <;> rename_i he <;> rw [fix_eval] at he
  · rw [he]
    dsimp only
    split <;> rename_i hd <;> rw [hd]
  · split <;> simp_all
    apply fix_eval

theorem ev_call (ticks : Nat) (dest : Option Nat) (xs : List bvi.exp) (handler : Option bvi.exp)
    (s1 : bviSem.state κ φ) (env : List bvlSem.v) :
    bviSem.evaluate ([.Call ticks dest xs handler],env,s1) =
      if dest = none ∧ handler.isSome then (Rerr (Rabort Rtype_error),s1) else
      match bviSem.evaluate (xs,env,s1) with
      | (.Rval vs,s) =>
        match bvlSem.find_code dest vs s.code with
        | none => (Rerr (Rabort Rtype_error),s)
        | some (args,x) =>
          if s.clock < ticks+1 then (Rerr (Rabort Rtimeout_error),{s with clock := 0}) else
          match bviSem.evaluate ([x],args,bviSem.dec_clock (ticks+1) s) with
          | (.Rerr (.Rraise (.Exn v)),t) =>
            if handler = none then (Rerr (Rraise (.Exn v)),t) else
              match bviSem.evaluate ([HOL.THE handler],v::env,t) with
              | (.Rerr (.Rraise (.Ret _)),s2) => (Rerr (Rabort Rtype_error),s2)
              | res => res
          | (.Rerr (.Rraise (.Ret _)),t) => (Rerr (Rabort Rtype_error),t)
          | res => res
      | res => res := by
  rw [bviSem.evaluate]
  by_cases h0 : dest = none ∧ handler.isSome
  · rw [if_pos h0,if_pos h0]
  · rw [if_neg h0,if_neg h0]
    split <;> rename_i he <;> rw [fix_eval] at he
    · rw [he]
      dsimp only
      split <;> rename_i hf <;> rw [hf]
      dsimp only
      split
      · rfl
      · split <;> rename_i hc <;> simp only [fix_eval] at *
        · rw [hc]; rfl
        · rw [hc]
        · split <;> simp_all
    · split <;> simp_all
      apply fix_eval

end Aux.M11PartF
