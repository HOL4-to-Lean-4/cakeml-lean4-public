import CakeML.Aux.M11PartE.Eval

open Classical HOL bvi_tmc
open semanticPrimitives (Rval Rerr Rabort Rtype_error)
noncomputable section
namespace Aux.M11PartE

mutual
theorem subst_effect {κ φ : Type} (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat)
    (j n : Nat) (env : List bvlSem.v) (s s1 : bviSem.state κ φ) (r : bviSem.bvi_result)
    (hs : subst xs E = some (e, us)) (hd : us.Nodup) (hj : j ∈ us)
    (hp : ∀ k, k < xs.length ∧ k ≠ j → pure_exp n (EL k xs))
    (hE : pure_exp (n + xs.length) E) (hn : n ≤ env.length)
    (he : bviSem.evaluate (xs, env, s) = (r, s1)) :
    bviSem.evaluate ([e], env, s) =
      match r with
      | Rval vs => bviSem.evaluate ([E], vs ++ env, s1)
      | Rerr err => (Rerr err, s1) := by
  cases E <;> simp only [subst] at hs
  all_goals try contradiction
  · rename_i i
    split at hs
    · next x hx =>
      have hm := (misc.LLOOKUP_EQ_EL xs i x).mp hx
      cases hs
      have hji : j = i := by simpa using hj
      subst j
      have hh := eval_except xs i n env s hm.1 hp hn
      rw [he] at hh
      rw [← hm.2] at hh
      cases r with
      | Rerr err => exact hh
      | Rval vs =>
        dsimp only at hh ⊢
        have hl := bviProps.evaluate_IMP_LENGTH xs env vs s s1 he
        have hi : i < vs.length := by
          have hix : i < xs.length := hm.1
          omega
        rw [hh, bviSem.evaluate, if_pos (by simp; omega),
          el_append_left vs env i hi]
    · cases hs
      simp at hj
  · rename_i op Es
    split at hs
    · contradiction
    · next es' us' hsub =>
      have hh := substs_effect xs Es es' us' j n env s s1 r hsub
      cases hs
      have hh' := hh hd hj hp hE.2 hn he
      rw [bviSem.evaluate_def.2.2.2.2.2.2.2.1, hh']
      cases r with
      | Rerr err => rfl
      | Rval vs =>
        dsimp only
        rw [bviSem.evaluate_def.2.2.2.2.2.2.2.1]
termination_by sizeOf E

theorem substs_effect {κ φ : Type} (xs Es es : List bvi.exp) (us : List Nat)
    (j n : Nat) (env : List bvlSem.v) (s s1 : bviSem.state κ φ) (r : bviSem.bvi_result)
    (hs : substs xs Es = some (es, us)) (hd : us.Nodup) (hj : j ∈ us)
    (hp : ∀ k, k < xs.length ∧ k ≠ j → pure_exp n (EL k xs))
    (hE : pure_exps (n + xs.length) Es) (hn : n ≤ env.length)
    (he : bviSem.evaluate (xs, env, s) = (r, s1)) :
    bviSem.evaluate (es, env, s) =
      match r with
      | Rval vs => bviSem.evaluate (Es, vs ++ env, s1)
      | Rerr err => (Rerr err, s1) := by
  cases Es with
  | nil => cases hs; simp at hj
  | cons E Es =>
    simp only [substs] at hs
    split at hs
    · next e' u1 es' u2 hhead htail =>
      cases hs
      obtain ⟨hd1, hd2, hdis⟩ := List.nodup_append.mp hd
      have hu1 := (Aux.EVERY_iff _ _).mp (subst_uses xs E e' u1 hhead)
      have hu2 := (Aux.EVERY_iff _ _).mp (substs_uses xs Es es' u2 htail)
      rcases List.mem_append.mp hj with hj | hj
      · have hh := subst_effect xs E e' u1 j n env s s1 r hhead hd1 hj hp hE.1 hn he
        rw [bviProps.evaluate_CONS, hh]
        cases r with
        | Rerr err => rfl
        | Rval vs =>
          dsimp only
          have ht := substs_eval xs Es es' u2 n env s vs s1 htail
            (fun k hk => hp k ⟨hu2 k hk, fun heq => hdis j hj k hk heq.symm⟩) he hn
          conv => rhs; rw [bviProps.evaluate_CONS]
          obtain ⟨v, hv⟩ := pure_eval (κ := κ) (φ := φ) (n + xs.length) E hE.1
            (vs ++ env) (by
              have hl := bviProps.evaluate_IMP_LENGTH xs env vs s s1 he
              simp; omega)
          rw [hv]
          dsimp only
          rw [ht]
      · have hpu1 : ∀ k ∈ u1, pure_exp n (EL k xs) := by
          intro k hk
          exact hp k ⟨hu1 k hk, fun heq => hdis k hk j hj heq⟩
        have hpe := subst_pure xs E e' u1 n hhead hE.1 hpu1
        obtain ⟨v, hv⟩ := pure_eval (κ := κ) (φ := φ) n e' hpe env hn
        have ht := substs_effect xs Es es' u2 j n env s s1 r htail hd2 hj hp hE.2 hn he
        rw [bviProps.evaluate_CONS, hv]
        dsimp only
        rw [ht]
        cases r with
        | Rerr err => rfl
        | Rval vs =>
          dsimp only
          have hh := subst_eval xs E e' u1 n env s vs s1 hhead hpu1 he hn s1
          rw [hv] at hh
          rw [bviProps.evaluate_CONS, ← hh]
    · contradiction
termination_by sizeOf Es
end

end Aux.M11PartE
