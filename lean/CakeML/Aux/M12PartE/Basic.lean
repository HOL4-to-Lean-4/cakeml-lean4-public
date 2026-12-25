/-
  Auxiliary lemmas (milestone 12) for the register allocator proofs:
  lists, sptrees and a small weakest-precondition calculus for the state-exception monad.
-/
import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Prelude.Translator
import CakeML.Aux.M3PartA.Unification

open Classical
noncomputable section
namespace Aux.M12PartE
open HOL reg_alloc ml_monadBase

/-! ## lists -/

theorem EL_LUPDATE {α : Type} [Nonempty α] (e : α) : ∀ (l : List α) (i j : Nat),
    EL j (LUPDATE e i l) = if j = i ∧ i < l.length then e else EL j l
  | [], i, j => by simp [LUPDATE]
  | a :: l, 0, j => by cases j <;> simp [LUPDATE, EL_zero, EL_succ]
  | a :: l, i + 1, 0 => by simp [LUPDATE, EL_zero]
  | a :: l, i + 1, j + 1 => by simp [LUPDATE, EL_succ, EL_LUPDATE e l i j]

theorem len_LUPDATE {α : Type} (e : α) (n : Nat) (l : List α) : (LUPDATE e n l).length = l.length := by
  simp [LUPDATE_eq]

theorem EL_mem {α : Type} [Nonempty α] {l : List α} {i : Nat} (h : i < l.length) : EL i l ∈ l := by
  rw [EL_eq i l h]; exact List.getElem_mem h

theorem mem_EL {α : Type} [Nonempty α] {l : List α} {x : α} (h : x ∈ l) : ∃ i, i < l.length ∧ EL i l = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, hi, EL_eq i l hi⟩

theorem EVERY_EL {α : Type} [Nonempty α] (P : α → Prop) (l : List α) :
    EVERY P l ↔ ∀ i, i < l.length → P (EL i l) := by
  rw [EVERY_iff]
  constructor
  · intro h i hi; exact h _ (EL_mem hi)
  · intro h x hx; obtain ⟨i, hi, rfl⟩ := mem_EL hx; exact h i hi

theorem EVERY_LUPDATE {α : Type} {P : α → Prop} {l : List α} {e : α} (n : Nat) (h : EVERY P l) (he : P e) :
    EVERY P (LUPDATE e n l) := by
  rw [EVERY_iff] at h ⊢
  rw [LUPDATE_eq]; intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact he

theorem mem_FILTER {α : Type} (P : α → Prop) (l : List α) (x : α) : x ∈ FILTER P l ↔ x ∈ l ∧ P x := by
  rw [FILTER_eq]; simp

theorem mem_PART {α : Type} (P : α → Prop) (x : α) : ∀ (l a b : List α),
    (x ∈ (PART P l a b).1 ↔ x ∈ a ∨ (x ∈ l ∧ P x)) ∧ (x ∈ (PART P l a b).2 ↔ x ∈ b ∨ (x ∈ l ∧ ¬ P x))
  | [], a, b => by simp [PART]
  | y :: l, a, b => by
    by_cases h : P y
    · simp only [PART, if_pos h, mem_PART P x l, List.mem_cons]
      constructor <;> constructor <;> intro hx <;> grind
    · simp only [PART, if_neg h, mem_PART P x l, List.mem_cons]
      constructor <;> constructor <;> intro hx <;> grind

theorem mem_PARTITION {α : Type} (P : α → Prop) (x : α) (l : List α) :
    (x ∈ (PARTITION P l).1 ↔ x ∈ l ∧ P x) ∧ (x ∈ (PARTITION P l).2 ↔ x ∈ l ∧ ¬ P x) := by
  simpa [PARTITION] using mem_PART P x l [] []

theorem len_REPLICATE {α : Type} (n : Nat) (x : α) : (REPLICATE n x).length = n := by simp [REPLICATE_eq]

theorem mem_REPLICATE {α : Type} {n : Nat} {x y : α} (h : y ∈ REPLICATE n x) : y = x := by
  rw [REPLICATE_eq] at h; exact List.eq_of_mem_replicate h

theorem EL_REPLICATE {α : Type} [Nonempty α] {n i : Nat} (x : α) (h : i < n) : EL i (REPLICATE n x) = x :=
  mem_REPLICATE (EL_mem (by rw [len_REPLICATE]; exact h))

theorem mem_GENLIST_id (n x : Nat) : x ∈ GENLIST id n ↔ x < n := by simp [GENLIST_eq]

theorem mem_COUNT_LIST (n x : Nat) : x ∈ COUNT_LIST n ↔ x < n := by simp [COUNT_LIST_eq]

theorem sort_le_sorted (l : List Nat) : SORTED (fun x y : Nat => x ≤ y) (mllist.sort (fun x y => x ≤ y) l) :=
  mllist.sort_SORTED _ _ ⟨fun _ _ _ h1 h2 => Nat.le_trans h1 h2, fun x y => Nat.le_total x y⟩

theorem nodup_map_on {α β : Type} {f : α → β} {l : List α} (h : l.Nodup)
    (hf : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) : (l.map f).Nodup := by
  unfold List.Nodup at h ⊢
  rw [List.pairwise_map]
  exact h.imp_of_mem fun ha hb hab e => hab (hf _ _ ha hb e)

theorem MEM_MAP_IMAGE_aux {α β : Type} (f : α → β) (l : List α) :
    (fun x => x ∈ l.map f) = IMAGE f (LIST_TO_SET l) := by
  apply set_ext; intro x
  rw [List.mem_map]
  exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h2.symm, h1⟩, fun ⟨a, h1, h2⟩ => ⟨a, h2, h1.symm⟩⟩

/-! ## sptrees -/

theorem lookup_difference {α β : Type} (t1 : spt α) (t2 : spt β) (k : Nat) :
    sptree.lookup k (sptree.difference t1 t2) = match sptree.lookup k t2 with
      | some _ => none | none => sptree.lookup k t1 := by
  induction t1 generalizing t2 k with
  | LN => cases h : sptree.lookup k t2 <;> simp [sptree.difference, lookup_LN]
  | LS a =>
    cases t2 <;> simp only [sptree.difference] <;>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, lookup_BS_zero, lookup_BS_odd, lookup_BS_even] <;>
    (split <;> rfl)
  | BN a b iha ihb =>
    cases t2 <;> simp only [sptree.difference, lookup_mk_BN] <;>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, lookup_BS_zero, lookup_BS_odd, lookup_BS_even, iha, ihb, match_none_none]
  | BS a x b iha ihb =>
    cases t2 <;> simp only [sptree.difference, lookup_mk_BN, lookup_mk_BS] <;>
    rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [lookup_LN, lookup_LS_zero, lookup_LS_odd, lookup_LS_even, lookup_BN_zero, lookup_BN_odd,
      lookup_BN_even, lookup_BS_zero, lookup_BS_odd, lookup_BS_even, iha, ihb]

theorem dom_iff {α : Type} (t : spt α) (k : Nat) : sptree.domain t k ↔ sptree.lookup k t ≠ none := by
  rw [domain_iff]; cases sptree.lookup k t <;> simp

theorem dom_insert {α : Type} (t : spt α) (k : Nat) (a : α) (x : Nat) :
    sptree.domain (sptree.insert k a t) x ↔ x = k ∨ sptree.domain t x := by
  rw [dom_iff, dom_iff, lookup_insert]; by_cases h : x = k <;> simp [h]

theorem dom_LN {α : Type} (x : Nat) : ¬ sptree.domain (LN : spt α) x := by
  rw [dom_iff]; simp [lookup_LN]

theorem num_set_ext (s t : num_set) (x : Nat) (y : Nat) (h : sptree.domain s x ↔ sptree.domain t y) :
    sptree.lookup x s = sptree.lookup y t := by
  rw [dom_iff, dom_iff] at h
  cases h1 : sptree.lookup x s <;> cases h2 : sptree.lookup y t <;> simp_all

theorem lrnext_pos (n : Nat) : 0 < sptree.lrnext n := by
  rw [lrnext_eq]; split
  · omega
  · have := lrnext_pos ((n - 1) / 2); omega
termination_by n
decreasing_by omega

theorem mem_foldi_pair {α : Type} : ∀ (t : spt α) (i : Nat) (acc : List (Nat × α)) (x : Nat) (w : α),
    (x, w) ∈ sptree.foldi (fun k v a => (k, v) :: a) i acc t ↔
      (∃ k, sptree.lookup k t = some w ∧ x = i + sptree.lrnext i * k) ∨ (x, w) ∈ acc := by
  intro t
  induction t with
  | LN => intro i acc x w; simp [sptree.foldi, lookup_LN]
  | LS a =>
    intro i acc x w
    simp only [sptree.foldi, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | h)
      · left; exact ⟨0, lookup_LS_zero _, by simp⟩
      · right; exact h
    · rintro (⟨k, hv, rfl⟩ | h)
      · left
        rcases key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [lookup_LS_zero] at hv; simp at hv; simp [hv]
        · rw [lookup_LS_odd] at hv; cases hv
        · rw [lookup_LS_even] at hv; cases hv
      · right; exact h
  | BN t1 t2 ih1 ih2 =>
    intro i acc x w
    simp only [sptree.foldi]
    rw [ih2, ih1, (lrnext_add i).1, (lrnext_add i).2]
    generalize sptree.lrnext i = L
    have e1 : ∀ k, L * (2 * k + 1) = 2 * L * k + L := fun k => by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm L 2]
    have e2 : ∀ k, L * (2 * k + 2) = 2 * L * k + 2 * L := fun k => by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2]
    constructor
    · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩ | h)
      · left; refine ⟨2 * k + 1, by rw [lookup_BN_odd]; exact hk, ?_⟩; rw [e1]; omega
      · left; refine ⟨2 * k + 2, by rw [lookup_BN_even]; exact hk, ?_⟩; rw [e2]; omega
      · right; exact h
    · rintro (⟨K, hv, hx⟩ | h)
      · rcases key_cases K with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [lookup_BN_zero] at hv; cases hv
        · rw [lookup_BN_odd] at hv; left; refine ⟨j, hv, ?_⟩; rw [e1] at hx; omega
        · rw [lookup_BN_even] at hv; right; left; refine ⟨j, hv, ?_⟩; rw [e2] at hx; omega
      · right; right; exact h
  | BS t1 a t2 ih1 ih2 =>
    intro i acc x w
    simp only [sptree.foldi]
    rw [ih2]
    simp only [List.mem_cons, Prod.mk.injEq]
    rw [ih1, (lrnext_add i).1, (lrnext_add i).2]
    generalize sptree.lrnext i = L
    have e1 : ∀ k, L * (2 * k + 1) = 2 * L * k + L := fun k => by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm L 2]
    have e2 : ∀ k, L * (2 * k + 2) = 2 * L * k + 2 * L := fun k => by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2]
    constructor
    · rintro (⟨k, hk, hx⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, hx⟩ | h)
      · left; refine ⟨2 * k + 1, by rw [lookup_BS_odd]; exact hk, ?_⟩; rw [e1]; omega
      · left; exact ⟨0, lookup_BS_zero _ _ _, by simp⟩
      · left; refine ⟨2 * k + 2, by rw [lookup_BS_even]; exact hk, ?_⟩; rw [e2]; omega
      · right; exact h
    · rintro (⟨K, hv, hx⟩ | h)
      · rcases key_cases K with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [lookup_BS_zero] at hv; right; left; simp at hv; simp [hv, hx]
        · rw [lookup_BS_odd] at hv; left; refine ⟨j, hv, ?_⟩; rw [e1] at hx; omega
        · rw [lookup_BS_even] at hv; right; right; left; refine ⟨j, hv, ?_⟩; rw [e2] at hx; omega
      · right; right; right; exact h

theorem mem_toAList {α : Type} (t : spt α) (k : Nat) (v : α) :
    (k, v) ∈ sptree.toAList t ↔ sptree.lookup k t = some v := by
  show (k, v) ∈ sptree.foldi (fun k v a => (k, v) :: a) 0 [] t ↔ _
  rw [mem_foldi_pair, lrnext_zero]; simp

theorem nodup_foldi {α : Type} : ∀ (t : spt α) (i : Nat) (acc : List (Nat × α)),
    (acc.map Prod.fst).Nodup →
    (∀ k v, sptree.lookup k t = some v → i + sptree.lrnext i * k ∉ acc.map Prod.fst) →
    ((sptree.foldi (fun k v a => (k, v) :: a) i acc t).map Prod.fst).Nodup := by
  intro t
  induction t with
  | LN => intro i acc h _; simpa [sptree.foldi] using h
  | LS a =>
    intro i acc h hd
    have := hd 0 a (lookup_LS_zero _)
    simp only [sptree.foldi, List.map_cons, List.nodup_cons]
    exact ⟨by simpa using this, h⟩
  | BN t1 t2 ih1 ih2 =>
    intro i acc h hd
    simp only [sptree.foldi]
    have hL := lrnext_pos i
    have l1 := (lrnext_add i).1
    have l2 := (lrnext_add i).2
    have hd1 := fun k v (hv : sptree.lookup k t1 = some v) =>
      hd (2 * k + 2) v (by rw [lookup_BN_even]; exact hv)
    have hd2 := fun k v (hv : sptree.lookup k t2 = some v) =>
      hd (2 * k + 1) v (by rw [lookup_BN_odd]; exact hv)
    apply ih2
    · apply ih1 _ _ h
      intro k v hv; have := hd1 k v hv
      rw [l2]; rw [show i + 2 * sptree.lrnext i + 2 * sptree.lrnext i * k = i + sptree.lrnext i * (2 * k + 2) by grind]
      exact this
    · intro k v hv hm
      rw [mem_foldi, l1, l2] at hm
      rcases hm with ⟨k', _, he⟩ | hm
      · have : sptree.lrnext i * (2 * k + 1) = sptree.lrnext i * (2 * k' + 2) := by grind
        have := Nat.eq_of_mul_eq_mul_left hL this
        omega
      · have := hd2 k v hv
        rw [show i + sptree.lrnext i + 2 * sptree.lrnext i * k = i + sptree.lrnext i * (2 * k + 1) by grind] at hm
        exact this hm
  | BS t1 a t2 ih1 ih2 =>
    intro i acc h hd
    simp only [sptree.foldi]
    have hL := lrnext_pos i
    have l1 := (lrnext_add i).1
    have l2 := (lrnext_add i).2
    have hd1 := fun k v (hv : sptree.lookup k t1 = some v) =>
      hd (2 * k + 2) v (by rw [lookup_BS_even]; exact hv)
    have hd2 := fun k v (hv : sptree.lookup k t2 = some v) =>
      hd (2 * k + 1) v (by rw [lookup_BS_odd]; exact hv)
    have hd0 := hd 0 a (lookup_BS_zero _ _ _)
    apply ih2
    · simp only [List.map_cons, List.nodup_cons]
      constructor
      · intro hm
        rw [mem_foldi, l2] at hm
        rcases hm with ⟨k', _, he⟩ | hm
        · have : 0 ≤ 2 * sptree.lrnext i * k' := Nat.zero_le _
          omega
        · exact hd0 (by simpa using hm)
      · apply ih1 _ _ h
        intro k v hv; have := hd1 k v hv
        rw [l2]; rw [show i + 2 * sptree.lrnext i + 2 * sptree.lrnext i * k = i + sptree.lrnext i * (2 * k + 2) by grind]
        exact this
    · intro k v hv hm
      simp only [List.map_cons, List.mem_cons] at hm
      rw [mem_foldi, l1, l2] at hm
      rcases hm with hm | ⟨k', _, he⟩ | hm
      · omega
      · have : sptree.lrnext i * (2 * k + 1) = sptree.lrnext i * (2 * k' + 2) := by grind
        have := Nat.eq_of_mul_eq_mul_left hL this
        omega
      · have := hd2 k v hv
        rw [show i + sptree.lrnext i + 2 * sptree.lrnext i * k = i + sptree.lrnext i * (2 * k + 1) by grind] at hm
        exact this hm

theorem nodup_toAList {α : Type} (t : spt α) : ((sptree.toAList t).map Prod.fst).Nodup :=
  nodup_foldi t 0 [] (by simp) (by simp)

theorem mem_keys {α : Type} (t : spt α) (x : Nat) :
    x ∈ (sptree.toAList t).map Prod.fst ↔ sptree.domain t x := misc.toAList_domain t x

theorem ALOOKUP_of_mem {α β : Type} (l : List (α × β)) (hn : (l.map Prod.fst).Nodup) (x : α) (v : β)
    (h : (x, v) ∈ l) : ALOOKUP l x = some v := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rw [ALOOKUP_cons]
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · have : a ≠ x := by
        rintro rfl; exact hn.1 (List.mem_map.2 ⟨_, h, rfl⟩)
      rw [if_neg this]; exact ih hn.2 h

theorem ALOOKUP_toAList {α : Type} (t : spt α) (k : Nat) : ALOOKUP (sptree.toAList t) k = sptree.lookup k t := by
  cases h : sptree.lookup k t with
  | some v => exact ALOOKUP_of_mem _ (nodup_toAList t) _ _ ((mem_toAList t k v).2 h)
  | none =>
    rw [ALOOKUP_none_iff, mem_keys, dom_iff]; simp [h]

theorem ALOOKUP_map_snd {α β γ : Type} (f : β → γ) (l : List (α × β)) (k : α) :
    ALOOKUP (l.map (fun p => (p.1, f p.2))) k = (ALOOKUP l k).map f := by
  induction l with
  | nil => simp [ALOOKUP]
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, ALOOKUP_cons, ih]; split <;> simp

theorem wf_fromAList {α : Type} (l : List (Nat × α)) : sptree.wf (sptree.fromAList l) := by
  induction l with
  | nil => trivial
  | cons p l ih => obtain ⟨a, b⟩ := p; exact M3PartA.wf_insert _ _ _ ih

theorem fromAList_map_toAList {α β : Type} (f : α → β) (t : spt α) (h : sptree.wf t) :
    sptree.fromAList ((sptree.toAList t).map (fun p => (p.1, f p.2))) = sptree.map f t := by
  apply M3PartA.tree_eq_of_lookup (wf_fromAList _) ((M3PartA.wf_map f t).2 h)
  intro k
  rw [lookup_fromAList, ALOOKUP_map_snd, ALOOKUP_toAList, lookup_map]

/-- The domain of `fromAList` of a list of keys with unit values. -/
theorem dom_fromAList_unit (l : List Nat) (x : Nat) :
    sptree.domain (sptree.fromAList (l.map (fun x => (x, ())))) x ↔ x ∈ l := by
  rw [dom_iff, lookup_fromAList, ALOOKUP_map_pair (fun _ => ())]; split <;> simp_all

/-! ## the monad -/

/-- `Ok m s Q`: `m` succeeds from `s` and its result and final state satisfy `Q`. -/
def Ok {σ α ε : Type} (m : M σ α ε) (s : σ) (Q : α → σ → Prop) : Prop :=
  ∃ a s', m s = (M_success a, s') ∧ Q a s'

theorem Ok.mono {σ α ε : Type} {m : M σ α ε} {s : σ} {P Q : α → σ → Prop} (h : Ok m s P)
    (hi : ∀ a s', P a s' → Q a s') : Ok m s Q := by
  obtain ⟨a, s', h1, h2⟩ := h; exact ⟨a, s', h1, hi _ _ h2⟩

theorem Ok_ret {σ α ε : Type} {a : α} {s : σ} {Q : α → σ → Prop} (h : Q a s) :
    Ok (st_ex_return a : M σ α ε) s Q := ⟨a, s, rfl, h⟩

theorem Ok_bind {σ α β ε : Type} {x : M σ α ε} {f : α → M σ β ε} {s : σ} {Q : β → σ → Prop}
    (h : Ok x s (fun a s' => Ok (f a) s' Q)) : Ok (st_ex_bind x f) s Q := by
  obtain ⟨a, s', h1, b, s'', h2, h3⟩ := h
  exact ⟨b, s'', by simp only [st_ex_bind, h1, h2], h3⟩

theorem Ok_seq {σ α β ε : Type} {x : M σ α ε} {f : M σ β ε} {s : σ} {Q : β → σ → Prop}
    (h : Ok x s (fun _ s' => Ok f s' Q)) : Ok (st_ex_ignore_bind x f) s Q := Ok_bind h

theorem Ok_ite {σ α ε : Type} {c : Prop} [Decidable c] {x y : M σ α ε} {s : σ} {Q : α → σ → Prop}
    (h1 : c → Ok x s Q) (h2 : ¬ c → Ok y s Q) : Ok (if c then x else y) s Q := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

/-- Chain an established specification with a continuation. -/
theorem Ok_then {σ α β ε : Type} {x : M σ α ε} {f : α → M σ β ε} {s : σ} {P : α → σ → Prop}
    {Q : β → σ → Prop} (h : Ok x s P) (hf : ∀ a s', P a s' → Ok (f a) s' Q) : Ok (st_ex_bind x f) s Q :=
  Ok_bind (h.mono hf)

theorem Ok_eq {σ α ε : Type} {m : M σ α ε} {s s' : σ} {a : α} {Q : α → σ → Prop}
    (h : m s = (M_success a, s')) (hQ : Q a s') : Ok m s Q := ⟨a, s', h, hQ⟩

section
variable {Q : List Nat → ra_state → Prop} {QN : Nat → ra_state → Prop} {QT : tag → ra_state → Prop}
  {QP : Prop → ra_state → Prop} {QU : Unit → ra_state → Prop} {s : ra_state} {n : Nat}

theorem Ok_adj_ls_sub (h : n < s.adj_ls.length) (hQ : Q (EL n s.adj_ls) s) : Ok (adj_ls_sub n) s Q :=
  ⟨_, s, by simp only [adj_ls_sub, Marray_sub, Msub_eq _ _ _ h], hQ⟩
theorem Ok_node_tag_sub (h : n < s.node_tag.length) (hQ : QT (EL n s.node_tag) s) : Ok (node_tag_sub n) s QT :=
  ⟨_, s, by simp only [node_tag_sub, Marray_sub, Msub_eq _ _ _ h], hQ⟩
theorem Ok_degrees_sub (h : n < s.degrees.length) (hQ : QN (EL n s.degrees) s) : Ok (degrees_sub n) s QN :=
  ⟨_, s, by simp only [degrees_sub, Marray_sub, Msub_eq _ _ _ h], hQ⟩
theorem Ok_coalesced_sub (h : n < s.coalesced.length) (hQ : QN (EL n s.coalesced) s) : Ok (coalesced_sub n) s QN :=
  ⟨_, s, by simp only [coalesced_sub, Marray_sub, Msub_eq _ _ _ h], hQ⟩
theorem Ok_move_related_sub (h : n < s.move_related.length) (hQ : QP (EL n s.move_related) s) :
    Ok (move_related_sub n) s QP :=
  ⟨_, s, by simp only [move_related_sub, Marray_sub, Msub_eq _ _ _ h], hQ⟩
theorem Ok_update_adj_ls {t : List Nat} (h : n < s.adj_ls.length)
    (hQ : QU () {s with adj_ls := LUPDATE t n s.adj_ls}) : Ok (update_adj_ls n t) s QU :=
  ⟨_, _, by simp only [update_adj_ls, Marray_update, Mupdate_eq _ _ _ _ h], hQ⟩
theorem Ok_update_node_tag {t : tag} (h : n < s.node_tag.length)
    (hQ : QU () {s with node_tag := LUPDATE t n s.node_tag}) : Ok (update_node_tag n t) s QU :=
  ⟨_, _, by simp only [update_node_tag, Marray_update, Mupdate_eq _ _ _ _ h], hQ⟩
theorem Ok_update_degrees {t : Nat} (h : n < s.degrees.length)
    (hQ : QU () {s with degrees := LUPDATE t n s.degrees}) : Ok (update_degrees n t) s QU :=
  ⟨_, _, by simp only [update_degrees, Marray_update, Mupdate_eq _ _ _ _ h], hQ⟩
theorem Ok_update_coalesced {t : Nat} (h : n < s.coalesced.length)
    (hQ : QU () {s with coalesced := LUPDATE t n s.coalesced}) : Ok (update_coalesced n t) s QU :=
  ⟨_, _, by simp only [update_coalesced, Marray_update, Mupdate_eq _ _ _ _ h], hQ⟩
theorem Ok_update_move_related {t : Prop} (h : n < s.move_related.length)
    (hQ : QU () {s with move_related := LUPDATE t n s.move_related}) : Ok (update_move_related n t) s QU :=
  ⟨_, _, by simp only [update_move_related, Marray_update, Mupdate_eq _ _ _ _ h], hQ⟩

theorem Ok_is_Fixed (h : n < s.node_tag.length) (hQ : ∀ b, QP b s) : Ok (is_Fixed n) s QP :=
  Ok_bind (Ok_node_tag_sub h (Ok_ret (hQ _)))
theorem Ok_is_Atemp (h : n < s.node_tag.length) (hQ : ∀ b, QP b s) : Ok (is_Atemp n) s QP :=
  Ok_bind (Ok_node_tag_sub h (Ok_ret (hQ _)))
theorem Ok_is_Fixed_k {k : Nat} (h : n < s.node_tag.length) (hQ : ∀ b, QP b s) : Ok (is_Fixed_k k n) s QP :=
  Ok_bind (Ok_node_tag_sub h (Ok_ret (hQ _)))
theorem Ok_considered_var {k : Nat} (h : n < s.node_tag.length) (hQ : ∀ b, QP b s) :
    Ok (considered_var k n) s QP :=
  Ok_bind (Ok_is_Atemp h fun _ => Ok_bind (Ok_is_Fixed_k h fun _ => Ok_ret (hQ _)))
theorem Ok_deg_or_inf {k : Nat} (h : n < s.node_tag.length) (h2 : n < s.degrees.length) (hQ : ∀ b, QN b s) :
    Ok (deg_or_inf k n) s QN :=
  Ok_bind (Ok_is_Fixed_k h fun _ => Ok_ite (fun _ => Ok_ret (hQ _)) (fun _ => Ok_degrees_sub h2 (hQ _)))
theorem Ok_is_not_coalesced (h : n < s.coalesced.length) (hQ : ∀ b, QP b s) : Ok (is_not_coalesced n) s QP :=
  Ok_bind (Ok_coalesced_sub h (Ok_ret (hQ _)))
theorem Ok_split_degree {d k : Nat} (h : n < d → n < s.coalesced.length ∧ n < s.degrees.length)
    (hQ : ∀ b, QP b s) : Ok (split_degree d k n) s QP :=
  Ok_ite (fun hd => Ok_bind (Ok_degrees_sub (h hd).2 (Ok_bind (Ok_is_not_coalesced (h hd).1 fun _ => Ok_ret (hQ _)))))
    (fun _ => Ok_ret (hQ _))
end

theorem Ok_FOREACH {σ α β ε : Type} {f : α → M σ β ε} (I : σ → Prop) : ∀ (ls : List α) (s : σ),
    (∀ x ∈ ls, ∀ s, I s → Ok (f x) s (fun _ s' => I s')) → I s →
    Ok (st_ex_FOREACH ls f) s (fun _ s' => I s')
  | [], s, _, hs => Ok_ret hs
  | x :: ls, s, h, hs => by
    refine Ok_seq ((h x (by simp) s hs).mono fun _ s' hs' => ?_)
    exact Ok_FOREACH I ls s' (fun y hy => h y (by simp [hy])) hs'

theorem Ok_FILTER {σ α ε : Type} {P : α → M σ Prop ε} (R : α → Prop) (s : σ) : ∀ (ls acc : List α),
    (∀ x ∈ ls, Ok (P x) s (fun b s' => s' = s ∧ (b → R x))) →
    Ok (st_ex_FILTER P ls acc) s (fun ts s' => s' = s ∧ ∀ x ∈ ts, x ∈ acc ∨ (x ∈ ls ∧ R x))
  | [], acc, _ => Ok_ret ⟨rfl, fun x hx => Or.inl hx⟩
  | x :: ls, acc, h => by
    refine Ok_bind ((h x (by simp)).mono ?_)
    rintro b s' ⟨rfl, hb⟩
    refine Ok_ite (fun hb' => ?_) (fun hb' => ?_)
    · refine (Ok_FILTER R _ ls (x :: acc) fun y hy => h y (by simp [hy])).mono ?_
      rintro ts s'' ⟨rfl, ht⟩
      refine ⟨rfl, fun y hy => ?_⟩
      rcases ht y hy with hy | hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inr ⟨by simp, hb hb'⟩
        · exact Or.inl hy
      · exact Or.inr ⟨by simp [hy.1], hy.2⟩
    · refine (Ok_FILTER R _ ls acc fun y hy => h y (by simp [hy])).mono ?_
      rintro ts s'' ⟨rfl, ht⟩
      refine ⟨rfl, fun y hy => ?_⟩
      rcases ht y hy with hy | hy
      · exact Or.inl hy
      · exact Or.inr ⟨by simp [hy.1], hy.2⟩

theorem Ok_PARTITION {σ α ε : Type} {P : α → M σ Prop ε} (s : σ) : ∀ (ls a b : List α),
    (∀ x ∈ ls, Ok (P x) s (fun _ s' => s' = s)) →
    Ok (st_ex_PARTITION P ls a b) s (fun r s' => s' = s ∧ (∀ x ∈ r.1, x ∈ a ∨ x ∈ ls) ∧ (∀ x ∈ r.2, x ∈ b ∨ x ∈ ls))
  | [], a, b, _ => Ok_ret ⟨rfl, fun x hx => Or.inl hx, fun x hx => Or.inl hx⟩
  | x :: ls, a, b, h => by
    refine Ok_bind ((h x (by simp)).mono ?_)
    rintro c s' rfl
    refine Ok_ite (fun hb' => ?_) (fun hb' => ?_)
    · refine (Ok_PARTITION _ ls (x :: a) b fun y hy => h y (by simp [hy])).mono ?_
      rintro ts s'' ⟨rfl, h1, h2⟩
      exact ⟨rfl, fun y hy => by have := h1 y hy; grind, fun y hy => by have := h2 y hy; grind⟩
    · refine (Ok_PARTITION _ ls a (x :: b) fun y hy => h y (by simp [hy])).mono ?_
      rintro ts s'' ⟨rfl, h1, h2⟩
      exact ⟨rfl, fun y hy => by have := h1 y hy; grind, fun y hy => by have := h2 y hy; grind⟩

theorem Ok_MAP {σ α β ε : Type} {f : α → M σ β ε} (s : σ) : ∀ (ls : List α),
    (∀ x ∈ ls, Ok (f x) s (fun _ s' => s' = s)) → Ok (st_ex_MAP f ls) s (fun _ s' => s' = s)
  | [], _ => Ok_ret rfl
  | x :: ls, h => by
    refine Ok_bind ((h x (by simp)).mono ?_)
    rintro b s' rfl
    refine Ok_bind ((Ok_MAP _ ls fun y hy => h y (by simp [hy])).mono ?_)
    rintro bs s' rfl
    exact Ok_ret rfl

end Aux.M12PartE
