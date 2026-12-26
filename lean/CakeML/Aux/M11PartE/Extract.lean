import CakeML.Aux.M11PartE.Labels

open Classical HOL bvi_tmc bviProps
noncomputable section

namespace Aux.M11PartE

variable (P : bvi.exp → Prop)
  (ho : ∀ op es, P (.Op op es) → ∀ e ∈ es, P e)
  (hc : ∀ ts dest es handler, P (.Call ts dest es handler) → ∀ e ∈ es, P e)

include ho hc

mutual
theorem extract_pred (n loc tag : Nat) (e : bvi.exp) (bs : List bvi.exp)
    (r : List Nat ⊕ call_block) (hp : P e)
    (h : bvi_to_cb_aux_sing n loc tag e = some (bs, r)) : ∀ b ∈ bs, P b := by
  cases e <;> simp only [bvi_to_cb_aux_sing] at h
  case Call ts dest args handler =>
    split at h
    · next bs' cb he =>
      cases h
      simp only [call_to_cb] at he
      split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, hr⟩
        exact hc ts dest args handler hp
      · contradiction
    · contradiction
  case Op op args =>
    split at h
    · next tag' ht =>
      split at h
      · contradiction
      · split at h
        · cases h; simpa using hp
        · contradiction
      · next bs' cb he =>
        have hh := extracts_pred n loc tag' args bs' (.inr cb) (ho op args hp) he
        cases h
        exact hh
    · split at h
      · cases h; simpa using hp
      · contradiction
  all_goals
    split at h
    · cases h; simpa using hp
    · contradiction
termination_by sizeOf e

theorem extracts_pred (n loc tag : Nat) (es bs : List bvi.exp)
    (r : List Nat ⊕ call_block) (hp : ∀ e ∈ es, P e)
    (h : bvi_to_cb_aux n loc tag es = some (bs, r)) : ∀ b ∈ bs, P b := by
  cases es with
  | nil => cases h; simp
  | cons e es =>
    cases es with
    | nil =>
      simp only [bvi_to_cb_aux] at h
      exact extract_pred n loc tag e bs r (hp e (by simp)) h
    | cons e2 es =>
      simp only [bvi_to_cb_aux] at h
      split at h
      · contradiction
      · next bs2 vs2 ht =>
        have hh := extracts_pred n loc tag (e2 :: es) bs2 (.inl vs2)
          (fun x hx => hp x (by simp [hx])) ht
        split at h
        · contradiction
        · next bs1 vs1 he =>
          have hi := extract_pred n loc tag e bs1 (.inl vs1) (hp e (by simp)) he
          split at h
          · cases h; simpa only [List.mem_append, or_imp, forall_and] using And.intro hi hh
          · contradiction
        · next bs1 tag' child he =>
          have hi := extract_pred n loc tag e bs1 _ (hp e (by simp)) he
          cases h
          simpa only [List.mem_append, or_imp, forall_and] using And.intro hi hh
        · contradiction
      · next bs2 cb ht =>
        have hh := extracts_pred n loc tag (e2 :: es) bs2 (.inr cb)
          (fun x hx => hp x (by simp [hx])) ht
        split at h
        · cases h
          simpa using And.intro (hp e (by simp)) hh
        · contradiction
termination_by sizeOf es
end

omit ho hc

theorem labels_mem (es : List bvi.exp) (e : bvi.exp) (he : e ∈ es) :
    SUBSET (get_code_labels e) (get_code_labels_list es) := by
  intro k hk
  rw [← labels_list_set]
  exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, hk⟩

theorem labels_op_child (all : HOL.set Nat) (op : closLang.op) (es : List bvi.exp)
    (h : SUBSET (get_code_labels (.Op op es)) all) :
    ∀ e ∈ es, SUBSET (get_code_labels e) all := by
  intro e he k hk
  apply h k
  rw [get_code_labels]
  exact Or.inr (labels_mem es e he k hk)

theorem labels_call_child (all : HOL.set Nat) (ts : Nat) (dest : Option Nat)
    (es : List bvi.exp) (handler : Option bvi.exp)
    (h : SUBSET (get_code_labels (.Call ts dest es handler)) all) :
    ∀ e ∈ es, SUBSET (get_code_labels e) all := by
  intro e he k hk
  apply h k
  rw [get_code_labels.eq_def]
  exact Or.inr (Or.inr (labels_mem es e he k hk))

end Aux.M11PartE
