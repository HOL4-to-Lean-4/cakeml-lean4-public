import CakeML.Aux.M11PartE.Pure
import CakeML.Aux.M11PartE.Subst
import CakeML.Compiler.Backend.Semantics.BviProps

open Classical HOL bvi_tmc
open semanticPrimitives (Rval Rerr Rabort Rtype_error)
noncomputable section

namespace Aux.M11PartE

theorem eval_append_congr {κ φ : Type} (xs xs' ys ys' : List bvi.exp)
    (env env' : List bvlSem.v)
    (hx : ∀ s : bviSem.state κ φ, bviSem.evaluate (xs, env, s) = bviSem.evaluate (xs', env', s))
    (hy : ∀ s : bviSem.state κ φ, bviSem.evaluate (ys, env, s) = bviSem.evaluate (ys', env', s))
    (s : bviSem.state κ φ) :
    bviSem.evaluate (xs ++ ys, env, s) = bviSem.evaluate (xs' ++ ys', env', s) := by
  simp only [bviProps.evaluate_APPEND, hx, hy]

theorem eval_index {κ φ : Type} (xs : List bvi.exp) (n : Nat) (env : List bvlSem.v)
    (s : bviSem.state κ φ) (vs : List bvlSem.v) (s1 : bviSem.state κ φ) (i : Nat)
    (he : bviSem.evaluate (xs, env, s) = (Rval vs, s1))
    (hi : i < xs.length) (hp : pure_exp n (EL i xs)) (hn : n ≤ env.length) :
    ∀ t : bviSem.state κ φ, bviSem.evaluate ([EL i xs], env, t) = (Rval [EL i vs], t) := by
  induction xs generalizing s vs s1 i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [bviProps.evaluate_CONS] at he
    cases hx : bviSem.evaluate ([x], env, s) with
    | mk r sx =>
      cases r with
      | Rerr err => simp [hx] at he
      | Rval ws =>
        cases ht : bviSem.evaluate (xs, env, sx) with
        | mk rt st =>
          cases rt with
          | Rerr err => simp [hx, ht] at he
          | Rval zs =>
            simp only [hx, ht, Prod.mk.injEq, semanticPrimitives.result.Rval.injEq] at he
            rcases he with ⟨rfl, rfl⟩
            cases i with
            | zero =>
              simp only [EL, HD] at hp ⊢
              obtain ⟨v, hv⟩ := pure_eval (κ := κ) (φ := φ) n x hp env hn
              have hh := (hv s).symm.trans hx
              simp only [Prod.mk.injEq, semanticPrimitives.result.Rval.injEq] at hh
              rcases hh with ⟨rfl, rfl⟩
              exact hv
            | succ i =>
              simp only [EL, TL] at hp ⊢
              exact ih sx zs st i ht (by simpa using hi) hp

theorem pures_of_index (n : Nat) (xs : List bvi.exp)
    (hp : ∀ i, i < xs.length → pure_exp n (EL i xs)) : pure_exps n xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨by simpa [EL, HD] using hp 0 (by simp), ?_⟩
    apply ih
    intro i hi
    simpa [EL, TL] using hp (i + 1) (by simp; omega)

theorem eval_except {κ φ : Type} (xs : List bvi.exp) (j n : Nat) (env : List bvlSem.v)
    (s : bviSem.state κ φ) (hj : j < xs.length)
    (hp : ∀ k, k < xs.length ∧ k ≠ j → pure_exp n (EL k xs)) (hn : n ≤ env.length) :
    bviSem.evaluate ([EL j xs], env, s) =
      match bviSem.evaluate (xs, env, s) with
      | (Rval vs, s1) => (Rval [EL j vs], s1)
      | (Rerr err, s1) => (Rerr err, s1) := by
  induction xs generalizing j s with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      have ht : pure_exps n xs := pures_of_index n xs (by
        intro i hi
        simpa [EL, TL] using hp (i + 1) ⟨by simp; omega, by omega⟩)
      obtain ⟨vs, hl, hv⟩ := pures_eval (κ := κ) (φ := φ) n xs ht env hn
      simp only [EL, HD]
      conv => rhs; rw [bviProps.evaluate_CONS]
      cases hx : bviSem.evaluate ([x], env, s) with
      | mk r sx =>
        cases r with
        | Rerr err => rfl
        | Rval ws =>
          obtain ⟨v, rfl⟩ := bviProps.evaluate_SING_IMP x env ws s sx hx
          dsimp only
          rw [hv]
          rfl
    | succ j =>
      have hpx : pure_exp n x := by
        simpa [EL, HD] using hp 0 ⟨by simp, by omega⟩
      obtain ⟨v, hv⟩ := pure_eval (κ := κ) (φ := φ) n x hpx env hn
      have he := ih j s (by simpa using hj) (by
        intro k hk
        simpa [EL, TL] using hp (k + 1) ⟨by simp; omega, by omega⟩)
      simp only [EL, TL] at he ⊢
      rw [he, bviProps.evaluate_CONS, hv]
      dsimp only
      cases ht : bviSem.evaluate (xs, env, s) with
      | mk r sx => cases r <;> rfl

theorem var_shift_eval {κ φ : Type} (i : Nat) (env vs : List bvlSem.v)
    (t : bviSem.state κ φ) :
    bviSem.evaluate ([bvi.exp.Var i], env, t) =
      bviSem.evaluate ([bvi.exp.Var (i + vs.length)], vs ++ env, t) := by
  conv => lhs; rw [bviSem.evaluate]
  conv => rhs; rw [bviSem.evaluate]
  have hb : i + vs.length < (vs ++ env).length ↔ i < env.length := by simp; omega
  simp only [hb, el_append_right]

mutual
theorem subst_eval {κ φ : Type} (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat)
    (n : Nat) (env : List bvlSem.v) (s : bviSem.state κ φ) (vs : List bvlSem.v)
    (s1 : bviSem.state κ φ) (hs : subst xs E = some (e, us))
    (hp : ∀ i ∈ us, pure_exp n (EL i xs))
    (he : bviSem.evaluate (xs, env, s) = (Rval vs, s1)) (hn : n ≤ env.length) :
    ∀ t : bviSem.state κ φ,
      bviSem.evaluate ([e], env, t) = bviSem.evaluate ([E], vs ++ env, t) := by
  cases E <;> simp only [subst] at hs
  all_goals try contradiction
  · rename_i i
    have hl := bviProps.evaluate_IMP_LENGTH xs env vs s s1 he
    split at hs
    · next x hx =>
      have hm := (misc.LLOOKUP_EQ_EL xs i x).mp hx
      have hi : i < xs.length := hm.1
      cases hs
      have hh := eval_index xs n env s vs s1 i he hm.1 (hp i (by simp)) hn
      intro t
      rw [hm.2, hh, bviSem.evaluate, if_pos (by simp; omega), el_append_left vs env i (by omega)]
    · next hx =>
      cases hs
      have hi : xs.length ≤ i := by
        by_cases hlt : i < xs.length
        · rw [misc.LLOOKUP_THM, if_pos hlt] at hx
          contradiction
        · omega
      have hi' : i = (i - xs.length) + vs.length := by omega
      intro t
      conv => rhs; rw [hi']
      exact var_shift_eval _ env vs t
  · rename_i op es
    split at hs
    · contradiction
    · next es' us' hsub =>
      have hh := substs_eval xs es es' us' n env s vs s1 hsub
      cases hs
      intro t
      conv => lhs; rw [bviSem.evaluate]
      conv => rhs; rw [bviSem.evaluate]
      rw [hh hp he hn]
termination_by sizeOf E

theorem substs_eval {κ φ : Type} (xs Es es : List bvi.exp) (us : List Nat)
    (n : Nat) (env : List bvlSem.v) (s : bviSem.state κ φ) (vs : List bvlSem.v)
    (s1 : bviSem.state κ φ) (hs : substs xs Es = some (es, us))
    (hp : ∀ i ∈ us, pure_exp n (EL i xs))
    (he : bviSem.evaluate (xs, env, s) = (Rval vs, s1)) (hn : n ≤ env.length) :
    ∀ t : bviSem.state κ φ,
      bviSem.evaluate (es, env, t) = bviSem.evaluate (Es, vs ++ env, t) := by
  cases Es with
  | nil => cases hs; intro t; simp [bviSem.evaluate]
  | cons E Es =>
    simp only [substs] at hs
    split at hs
    · next e' u1 es' u2 hE hEs =>
      have hh := subst_eval xs E e' u1 n env s vs s1 hE
      have ht := substs_eval xs Es es' u2 n env s vs s1 hEs
      cases hs
      have hh' := hh (fun i hi => hp i (List.mem_append_left _ hi)) he hn
      have ht' := ht (fun i hi => hp i (List.mem_append_right _ hi)) he hn
      intro t
      conv => lhs; rw [bviProps.evaluate_CONS]
      conv => rhs; rw [bviProps.evaluate_CONS]
      simp only [hh', ht']
    · contradiction
termination_by sizeOf Es
end

theorem inline_eval {κ φ : Type} (m : Nat) (b E : bvi.exp) (env : List bvlSem.v)
    (h : bvi_tmc.inline m b = some E) (hn : m ≤ env.length) :
    ∀ s : bviSem.state κ φ, bviSem.evaluate ([b], env, s) = bviSem.evaluate ([E], env, s) := by
  cases b <;> simp only [bvi_tmc.inline] at h
  all_goals try contradiction
  all_goals try (cases h; exact fun _ => rfl)
  rename_i xs b
  split at h
  · next hp =>
    have hxs := pures_of_index m xs (by
      intro i hi
      apply hp
      rw [Aux.EL_eq i xs hi]
      exact List.getElem_mem hi)
    obtain ⟨vs, hl, hv⟩ := pures_eval (κ := κ) (φ := φ) m xs hxs env hn
    split at h
    · contradiction
    · next b' hb =>
      have hi := inline_eval (κ := κ) (φ := φ) (m + xs.length) b b' (vs ++ env) hb
        (by simp; omega)
      split at h
      · next e us hs =>
        have hu := (Aux.EVERY_iff _ _).mp (subst_uses xs b' e us hs)
        have he := subst_eval (κ := κ) (φ := φ) xs b' e us m env
        split at h
        · cases h
          intro s
          have he' := he s vs s hs (by
            intro i hi
            apply hp
            rw [Aux.EL_eq i xs (hu i hi)]
            exact List.getElem_mem (hu i hi)) (hv s) hn s
          rw [bviSem.evaluate, hv]
          simp only [bviSem.fix_clock, Nat.min_self]
          exact (hi s).trans he'.symm
        · contradiction
      · contradiction
  · contradiction
termination_by sizeOf b

end Aux.M11PartE
