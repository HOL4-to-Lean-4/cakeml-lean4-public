import CakeML.Aux.M11PartE.Pure

open Classical HOL bvi_tmc
noncomputable section

namespace Aux.M11PartE

theorem bind_shift {α : Type} (es : List α) (n k : Nat) :
    (bind (n + k) es).fst = shift_vars k (bind n es).fst := by
  induction es generalizing n with
  | nil => simp [bvi_tmc.bind, shift_vars]
  | cons e es ih =>
    simp only [bvi_tmc.bind, shift_vars, List.cons.injEq]
    exact ⟨trivial, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n + 1)⟩

theorem extract_inl (n loc tag : Nat) (e : bvi.exp) (bs : List bvi.exp) (vs : List Nat)
    (h : bvi_to_cb_aux_sing n loc tag e = some (bs, .inl vs)) :
    bs = [e] ∧ vs = [0] ∧ pure_exp n e := by
  cases e <;> simp only [bvi_to_cb_aux_sing] at h
  case Call ts dest args handler =>
    split at h <;> simp_all
  case Op op args =>
    split at h
    · split at h
      · simp at h
      · split at h
        · next hp => cases h; exact ⟨rfl, rfl, hp⟩
        · contradiction
      · simp at h
    · split at h
      · next hp => cases h; exact ⟨rfl, rfl, hp⟩
      · contradiction
  all_goals
    split at h
    · next hp => cases h; exact ⟨rfl, rfl, hp⟩
    · contradiction

theorem extracts_inl (n loc tag : Nat) (es bs : List bvi.exp) (vs : List Nat)
    (h : bvi_to_cb_aux n loc tag es = some (bs, .inl vs)) :
    bs = es ∧ vs = (bind 0 es).fst ∧ pure_exps n es := by
  induction es generalizing bs vs with
  | nil => cases h; exact ⟨rfl, by simp [bvi_tmc.bind], trivial⟩
  | cons e es ih =>
    cases es with
    | nil =>
      simp only [bvi_to_cb_aux] at h
      obtain ⟨rfl, rfl, hp⟩ := extract_inl n loc tag e bs vs h
      exact ⟨rfl, by simp [bvi_tmc.bind], hp, trivial⟩
    | cons e2 es =>
      simp only [bvi_to_cb_aux] at h
      split at h
      · contradiction
      · next bs2 vs2 ht =>
        obtain ⟨rfl, rfl, hp2⟩ := ih _ _ ht
        split at h
        · contradiction
        · next bs1 vs1 he =>
          obtain ⟨rfl, rfl, hp1⟩ := extract_inl n loc tag e bs1 vs1 he
          split at h
          · cases h
            refine ⟨rfl, ?_, hp1, hp2⟩
            simp only [List.length_singleton, List.singleton_append, ← bind_shift]
            simp only [bvi_tmc.bind]
          · contradiction
        · simp at h
        · contradiction
      · split at h <;> simp at h

theorem pure_bind_eval {κ φ : Type} (n : Nat) (es : List bvi.exp)
    (hp : pure_exps n es) (env : List bvlSem.v) (hn : n ≤ env.length) :
    ∃ vs, ∀ s : bviSem.state κ φ,
      bviSem.evaluate (es, env, s) = (semanticPrimitives.Rval vs, s) ∧
      bviSem.evaluate (((bind 0 es).fst).map bvi.exp.Var, vs, s) =
        (semanticPrimitives.Rval vs, s) := by
  obtain ⟨vs, hl, he⟩ := pures_eval (κ := κ) (φ := φ) n es hp env hn
  have hb := bind_values es [] vs hl.symm
  simp only [List.nil_append, List.length_nil] at hb
  refine ⟨vs, fun s => ⟨he s, ?_⟩⟩
  rw [eval_vars, if_pos hb.1, hb.2]

end Aux.M11PartE
