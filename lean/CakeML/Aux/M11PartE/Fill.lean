import CakeML.Aux.M11PartE.Eval

open Classical HOL semanticPrimitives
noncomputable section
namespace Aux.M11PartE

theorem fill_eval {κ φ : Type} (e : bvi.exp) (n : Nat) (env : List bvlSem.v)
    (s t : bviSem.state κ φ) (r : bviSem.bvi_result)
    (he : bviSem.evaluate ([e], env, s) = (r, t)) (hn : n + 1 < env.length) :
    bviSem.evaluate ([bvi_tmc.fill_hole n (n + 1) e], env, s) =
      match r with
      | .Rerr er => (.Rerr er, t)
      | .Rval vs =>
        match bviSem.do_app (.MemOp .UpdateCons) [EL n env, EL (n + 1) env, HD vs] t with
        | .Rerr er => (.Rerr er, t)
        | .Rval (v, u) => (.Rval [v], u) := by
  conv => lhs; rw [bvi_tmc.fill_hole, bviSem.evaluate_def.2.2.2.2.2.2.2.1, bviProps.evaluate_CONS, he]
  cases r with
  | Rerr er => rfl
  | Rval vs =>
    dsimp only
    have h1 : bviSem.evaluate ([bvi.exp.Var (n + 1)], env, t) = (.Rval [EL (n + 1) env], t) := by
      rw [bviSem.evaluate]
      simp [hn]
    have h0 : bviSem.evaluate ([bvi.exp.Var n], env, t) = (.Rval [EL n env], t) := by
      rw [bviSem.evaluate]
      simp [show n < env.length by omega]
    rw [bviProps.evaluate_CONS, h1]
    dsimp only
    rw [h0]
    simp only [HD, REVERSE, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    split <;> simp_all

end Aux.M11PartE
