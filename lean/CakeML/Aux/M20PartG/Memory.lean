import CakeML.Aux.M20PartG.Basic

noncomputable section
open Classical HOL set_sep wordSem misc
namespace Aux.M20PartG

theorem read_cons {α β : Type} (a : word α) (n : Nat) (m : word α → Option β)
    (xs : List β) (h : read_bytearray a (n + 1) m = some xs) :
    ∃ b bs, m a = some b ∧ read_bytearray (a + 1) n m = some bs ∧ xs = b :: bs := by
  unfold read_bytearray at h
  cases he : m a with
  | none => rw [he] at h; contradiction
  | some b =>
    rw [he] at h
    cases ht : read_bytearray (a + 1) n m with
    | none => rw [ht] at h; contradiction
    | some bs =>
      rw [ht] at h
      exact ⟨b, bs, rfl, rfl, (Option.some.inj h).symm⟩

theorem load_byte_domain {α : Type} (m : word α → word_loc α) (d : set (word α))
    (be : Prop) (a : word α) (x : word8) (h : mem_load_byte_aux m d be a = some x) :
    d (byte_align a) := by
  unfold mem_load_byte_aux at h
  split at h
  · contradiction
  · split at h
    · assumption
    · contradiction

theorem write_ignore {α : Type} (d1 d : set (word α)) (m1 m : word α → word_loc α)
    (be : Prop) (bs : List word8) (a : word α) (xs : List word8) (z : word α)
    (hr : read_bytearray a bs.length (mem_load_byte_aux m1 d1 be) = some xs)
    (hz : ¬d1 z) : write_bytearray a bs m d be z = m z := by
  induction bs generalizing a xs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨v, vs, hv, ht, _⟩ := read_cons a bs.length _ xs hr
    have hd := load_byte_domain m1 d1 be a v hv
    have he : byte_align a ≠ z := by intro he; exact hz (he ▸ hd)
    simp only [write_bytearray, mem_store_byte_aux]
    split
    · split
      · simp only [UPDATE, he, if_false]
        exact ih (a + 1) vs ht
      · rfl
    · rfl

theorem write_agree {α : Type} (d1 d : set (word α)) (be : Prop) (bs : List word8)
    (a : word α) (m1 m : word α → word_loc α) (xs : List word8) (z : word α)
    (hd : ∀ a, d1 a → d a) (hm : ∀ a, d1 a → m1 a = m a)
    (hr : read_bytearray a bs.length (mem_load_byte_aux m1 d1 be) = some xs)
    (hz : m1 z = m z) : write_bytearray a bs m1 d1 be z = write_bytearray a bs m d be z := by
  induction bs generalizing a xs z with
  | nil => exact hz
  | cons b bs ih =>
    obtain ⟨v, vs, hv, ht, _⟩ := read_cons a bs.length _ xs hr
    have hd1 := load_byte_domain m1 d1 be a v hv
    have hd2 := hd _ hd1
    have he := ih (a + 1) vs (byte_align a) ht (hm _ hd1)
    simp only [write_bytearray, mem_store_byte_aux]
    rw [← he]
    split
    · simp only [hd1, hd2, if_true]
      by_cases hez : byte_align a = z
      · simp only [UPDATE, hez, if_true]
      · simp only [UPDATE, hez, if_false]
        exact ih (a + 1) vs z ht hz
    · exact hz

theorem graph_iff {α β : Type} (m : α → β) (d : set α) (a : α) (b : β) :
    fun2set (m, d) (a, b) ↔ d a ∧ b = m a := by
  constructor
  · rintro ⟨z, he, hz⟩
    have ha := congrArg Prod.fst he
    have hb := congrArg Prod.snd he
    dsimp only at ha hb
    subst z
    exact ⟨hz, hb⟩
  · rintro ⟨hd, rfl⟩
    exact ⟨a, rfl, hd⟩

theorem frame_split {α β : Type} (m1 m m1' m' : α → β) (d1 d : set α)
    (v : set (α × β)) (hs : SPLIT (fun2set (m, d)) (fun2set (m1, d1), v))
    (hin : ∀ a, d1 a → m1' a = m' a) (hout : ∀ a, ¬d1 a → m' a = m a) :
    SPLIT (fun2set (m', d)) (fun2set (m1', d1), v) := by
  obtain ⟨hu, hj⟩ := (split_iff _ _ _).mp hs
  have hread (a : α) (ha : d1 a) : d a ∧ m1 a = m a := by
    apply (graph_iff _ _ _ _).mp
    exact (hu (a, m1 a)).mpr (Or.inl ((graph_iff _ _ _ _).mpr ⟨ha, rfl⟩))
  have hv (a : α) (b : β) (h : v (a, b)) : d a ∧ b = m a ∧ ¬d1 a := by
    obtain ⟨hd, hb⟩ := (graph_iff _ _ _ _).mp ((hu (a, b)).mpr (Or.inr h))
    refine ⟨hd, hb, ?_⟩
    intro ha
    apply hj (a, b)
    exact ⟨(graph_iff _ _ _ _).mpr ⟨ha, hb.trans (hread a ha).2.symm⟩, h⟩
  apply (split_iff _ _ _).mpr
  constructor
  · rintro ⟨a, b⟩
    constructor
    · intro h
      obtain ⟨hd, hb⟩ := (graph_iff _ _ _ _).mp h
      by_cases ha : d1 a
      · exact Or.inl ((graph_iff _ _ _ _).mpr ⟨ha, hb.trans (hin a ha).symm⟩)
      · right
        have hb' : b = m a := hb.trans (hout a ha)
        have hm := (hu (a, b)).mp ((graph_iff _ _ _ _).mpr ⟨hd, hb'⟩)
        rcases hm with hm | hm
        · exact False.elim (ha ((graph_iff _ _ _ _).mp hm).1)
        · exact hm
    · intro h
      apply (graph_iff _ _ _ _).mpr
      rcases h with h | h
      · obtain ⟨ha, hb⟩ := (graph_iff _ _ _ _).mp h
        exact ⟨(hread a ha).1, hb.trans (hin a ha)⟩
      · obtain ⟨ha, hb, hn⟩ := hv a b h
        exact ⟨ha, hb.trans (hout a hn).symm⟩
  · rintro ⟨a, b⟩ ⟨h1, h2⟩
    exact (hv a b h2).2.2 ((graph_iff _ _ _ _).mp h1).1

end Aux.M20PartG
