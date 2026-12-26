import CakeML.Aux.M11PartE.Basic

open Classical HOL bvi_tmc
open semanticPrimitives (Rval Rerr Rabort Rtype_error)
noncomputable section

namespace Aux.M11PartE

theorem pure_app {κ φ : Type} (op : closLang.op) (es : List bvi.exp)
    (vs : List bvlSem.v) (hp : pure_op op es) (hl : es.length = vs.length) :
    ∃ v, ∀ s : bviSem.state κ φ, bviSem.do_app op vs s = Rval (v, s) := by
  unfold pure_op at hp
  split at hp
  · next n =>
    have hv : vs = [] := by cases vs <;> simp_all
    subst vs
    refine ⟨.Number n, fun s => ?_⟩
    simp [bviSem.do_app, bviSem.do_app_aux, hp]
  · next tag =>
    refine ⟨.Block tag vs, fun s => ?_⟩
    simp [bviSem.do_app, bviSem.do_app_aux, bvlSem.bvl_do_app_Cons,
      bviSem.bvl_to_bvi, bviSem.bvi_to_bvl]
  · contradiction

mutual
theorem pure_eval {κ φ : Type} (n : Nat) (e : bvi.exp) (hp : pure_exp n e)
    (env : List bvlSem.v) (hn : n ≤ env.length) :
    ∃ v, ∀ s : bviSem.state κ φ, bviSem.evaluate ([e], env, s) = (Rval [v], s) := by
  cases e <;> simp only [pure_exp] at hp
  all_goals try contradiction
  · rename_i i
    refine ⟨EL i env, fun s => ?_⟩
    rw [bviSem.evaluate, if_pos (by omega)]
  · rename_i es e
    obtain ⟨vs, hl, hv⟩ := pures_eval (κ := κ) (φ := φ) n es hp.2 env hn
    obtain ⟨v, he⟩ := pure_eval (κ := κ) (φ := φ) n e hp.1 (vs ++ env) (by simp; omega)
    refine ⟨v, fun s => ?_⟩
    rw [bviSem.evaluate, hv]
    simpa only [bviSem.fix_clock, Nat.min_self] using he s
  · rename_i op es
    obtain ⟨vs, hl, hv⟩ := pures_eval (κ := κ) (φ := φ) n es hp.2 env hn
    obtain ⟨v, ha⟩ := pure_app (κ := κ) (φ := φ) op es vs.reverse hp.1 (by simpa using hl)
    refine ⟨v, fun s => ?_⟩
    rw [bviSem.evaluate, hv]
    simp only [bviSem.fix_clock, Nat.min_self]
    rw [ha]
termination_by sizeOf e

theorem pures_eval {κ φ : Type} (n : Nat) (es : List bvi.exp) (hp : pure_exps n es)
    (env : List bvlSem.v) (hn : n ≤ env.length) :
    ∃ vs, es.length = vs.length ∧
      ∀ s : bviSem.state κ φ, bviSem.evaluate (es, env, s) = (Rval vs, s) := by
  cases es with
  | nil => exact ⟨[], rfl, fun s => by rw [bviSem.evaluate]⟩
  | cons e es =>
    obtain ⟨v, hv⟩ := pure_eval (κ := κ) (φ := φ) n e hp.1 env hn
    cases es with
    | nil => exact ⟨[v], rfl, hv⟩
    | cons e2 es =>
      obtain ⟨vs, hl, ht⟩ := pures_eval (κ := κ) (φ := φ) n (e2 :: es) hp.2 env hn
      refine ⟨v :: vs, by simpa using hl, fun s => ?_⟩
      rw [bviSem.evaluate, hv]
      simp only [bviSem.fix_clock, Nat.min_self]
      rw [ht]
      rfl
termination_by sizeOf es
end

end Aux.M11PartE
