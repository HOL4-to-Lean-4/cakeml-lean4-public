/-
  Helper lemmas (part D): HOL4 list/string library constants in terms of Lean core.
-/
import CakeML.Prelude.String
import CakeML.Prelude.PredSet
open Classical

namespace Aux
open HOL

theorem PD_HD_cons {α : Type} [Nonempty α] (h : α) (t : List α) : HD (h :: t) = h := rfl

theorem PD_EL_eq {α : Type} [Nonempty α] : ∀ (n : Nat) (l : List α) (h : n < l.length), EL n l = l[n]
  | 0, x :: _, _ => rfl
  | n + 1, _ :: t, h => by
    show EL n t = _
    rw [PD_EL_eq n t (by simp at h; omega)]
    rfl

theorem PD_EL_cons_succ {α : Type} [Nonempty α] (n : Nat) (h : α) (t : List α) :
    EL (n + 1) (h :: t) = EL n t := rfl

theorem PD_EL_zero {α : Type} [Nonempty α] (h : α) (t : List α) : EL 0 (h :: t) = h := rfl

theorem PD_SEG_eq {α : Type} : ∀ (m k : Nat) (l : List α), k + m ≤ l.length → SEG m k l = (l.drop k).take m
  | 0, _, _, _ => by simp [SEG]
  | m + 1, 0, x :: l, h => by
    simp only [SEG]
    rw [PD_SEG_eq m 0 l (by simp at h; omega)]
    simp
  | m + 1, k + 1, _ :: l, h => by
    simp only [SEG]
    rw [PD_SEG_eq (m + 1) k l (by simp at h; omega)]
    simp
  | m + 1, k, [], h => by simp at h

theorem PD_FLAT_eq {α : Type} : ∀ (l : List (List α)), FLAT l = l.flatten
  | [] => rfl
  | h :: t => by simp [FLAT, PD_FLAT_eq t]

theorem PD_FILTER_eq {α : Type} (P : α → Prop) : ∀ (l : List α), FILTER P l = l.filter (fun x => decide (P x))
  | [] => rfl
  | h :: t => by
    simp only [FILTER, List.filter]
    by_cases hp : P h <;> simp [hp, PD_FILTER_eq P t]

theorem PD_FILTER_cons {α : Type} (P : α → Prop) (h : α) (t : List α) :
    FILTER P (h :: t) = if P h then h :: FILTER P t else FILTER P t := rfl

theorem PD_isPREFIX_iff {α : Type} : ∀ (a b : List α), isPREFIX a b ↔ a <+: b
  | [], b => by simp [isPREFIX]
  | _ :: _, [] => by simp [isPREFIX]
  | h :: t, h' :: t' => by
    simp only [isPREFIX, List.cons_prefix_cons, PD_isPREFIX_iff t t']

theorem PD_ALL_DISTINCT_iff {α : Type} : ∀ (l : List α), ALL_DISTINCT l ↔ l.Nodup
  | [] => by simp [ALL_DISTINCT]
  | h :: t => by simp [ALL_DISTINCT, PD_ALL_DISTINCT_iff t]

theorem PD_ALL_DISTINCT_MAP_inj {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b) :
    ∀ (l : List α), ALL_DISTINCT (l.map f) ↔ ALL_DISTINCT l
  | [] => by simp [ALL_DISTINCT]
  | h :: t => by
    simp only [List.map_cons, ALL_DISTINCT, PD_ALL_DISTINCT_MAP_inj f hf t]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun hm => h1 (List.mem_map_of_mem hm), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun hm => ?_, h2⟩
      obtain ⟨a, ha, he⟩ := List.mem_map.1 hm
      exact h1 (hf _ _ he ▸ ha)

theorem PD_SPLITP_cons {α : Type} (P : α → Prop) (x : α) (l : List α) :
    SPLITP P (x :: l) = if P x then ([], x :: l) else (x :: (SPLITP P l).1, (SPLITP P l).2) := rfl

theorem PD_SPLITP_nil {α : Type} (P : α → Prop) : SPLITP P ([] : List α) = ([], []) := rfl

/-! string_lt -/

theorem PD_char_eq_iff (a b : char) : a = b ↔ ORD a = ORD b := by
  constructor
  · intro h; rw [h]
  · intro h
    cases a with | mk va => cases b with | mk vb =>
    simp only [ORD] at h
    have : va = vb := Fin.ext h
    rw [this]

theorem PD_string_lt_irrefl : ∀ (s : string), ¬ string_lt s s
  | [] => by simp [string_lt]
  | c :: s => by
    simp only [string_lt, char_lt, true_and]
    intro h
    rcases h with h | h
    · omega
    · exact PD_string_lt_irrefl s h

theorem PD_string_lt_trans : ∀ (a b c : string), string_lt a b → string_lt b c → string_lt a c
  | _, [], _, h, _ => by simp [string_lt] at h
  | _, _, [], _, h => by simp [string_lt] at h
  | [], _ :: _, _ :: _, _, _ => by simp [string_lt]
  | x :: a, y :: b, z :: c, h1, h2 => by
    simp only [string_lt, char_lt] at *
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨rfl, PD_string_lt_trans a b c h1 h2⟩

theorem PD_string_lt_tri : ∀ (a b : string), string_lt a b ∨ a = b ∨ string_lt b a
  | [], [] => by simp
  | [], _ :: _ => by simp [string_lt]
  | _ :: _, [] => by simp [string_lt]
  | x :: a, y :: b => by
    simp only [string_lt, char_lt, List.cons.injEq]
    by_cases hxy : ORD x < ORD y
    · left; left; exact hxy
    by_cases hyx : ORD y < ORD x
    · right; right; left; exact hyx
    have hx : x = y := (PD_char_eq_iff x y).2 (by omega)
    subst hx
    rcases PD_string_lt_tri a b with h | h | h
    · left; right; exact ⟨rfl, h⟩
    · right; left; exact ⟨rfl, h⟩
    · right; right; right; exact ⟨rfl, h⟩

theorem PD_string_lt_asym (a b : string) (h1 : string_lt a b) (h2 : string_lt b a) : False :=
  PD_string_lt_irrefl a (PD_string_lt_trans a b a h1 h2)

/-- `string_lt a b'` with `b'` a prefix of `b` gives `string_lt a b`. -/
theorem PD_string_lt_prefix_right : ∀ (a b' b : string), string_lt a b' → b' <+: b → string_lt a b
  | _, [], _, h, _ => by simp [string_lt] at h
  | [], _ :: _, b, _, hp => by
    rcases hp with ⟨t, rfl⟩
    simp [string_lt]
  | x :: a, y :: b', b, h, hp => by
    rcases hp with ⟨t, rfl⟩
    simp only [List.cons_append, string_lt] at *
    rcases h with h | ⟨rfl, h⟩
    · left; exact h
    · right; exact ⟨rfl, PD_string_lt_prefix_right a b' (b' ++ t) h ⟨t, rfl⟩⟩

theorem PD_string_lt_of_prefix : ∀ (a b : string), a <+: b → a ≠ b → string_lt a b
  | [], [], _, h => absurd rfl h
  | [], _ :: _, _, _ => by simp [string_lt]
  | _ :: _, [], hp, _ => by simp at hp
  | x :: a, y :: b, hp, hne => by
    simp only [List.cons_prefix_cons] at hp
    obtain ⟨rfl, hp⟩ := hp
    show char_lt x x ∨ (x = x ∧ string_lt a b)
    right
    refine ⟨rfl, PD_string_lt_of_prefix a b hp ?_⟩
    intro h; exact hne (by rw [h])

theorem PD_not_string_lt_of_prefix : ∀ (a b : string), b <+: a → ¬ string_lt a b
  | _, [], _ => by simp [string_lt]
  | [], _ :: _, hp => by simp at hp
  | x :: a, y :: b, hp => by
    simp only [List.cons_prefix_cons] at hp
    obtain ⟨rfl, hp⟩ := hp
    simp only [string_lt, char_lt, true_and]
    intro h
    rcases h with h | h
    · omega
    · exact PD_not_string_lt_of_prefix a b hp h

theorem PD_string_lt_take_mono : ∀ (s1 s2 : string) (x : Nat),
    string_lt s1 s2 → string_lt (s1.take x) (s2.take x) ∨ s1.take x = s2.take x
  | _, [], _, h => by simp [string_lt] at h
  | [], _ :: _, x, _ => by
    cases x
    · right; simp
    · left; simp [string_lt]
  | a :: s1, b :: s2, x, h => by
    cases x with
    | zero => right; simp
    | succ x =>
      simp only [List.take_succ_cons, string_lt, List.cons.injEq] at *
      rcases h with h | ⟨rfl, h⟩
      · left; left; exact h
      · rcases PD_string_lt_take_mono s1 s2 x h with h' | h'
        · left; right; exact ⟨rfl, h'⟩
        · right; exact ⟨rfl, h'⟩

theorem PD_string_lt_remove_take : ∀ (s1 s2 : string) (x : Nat),
    string_lt (s1.take x) (s2.take x) → string_lt s1 s2
  | s1, s2, 0, h => by simp [string_lt] at h
  | _, [], _ + 1, h => by simp [string_lt] at h
  | [], _ :: _, _ + 1, _ => by simp [string_lt]
  | a :: s1, b :: s2, x + 1, h => by
    simp only [List.take_succ_cons, string_lt] at *
    rcases h with h | ⟨rfl, h⟩
    · left; exact h
    · right; exact ⟨rfl, PD_string_lt_remove_take s1 s2 x h⟩

/-! LEAST / OLEAST -/

theorem PD_LEAST_spec (P : Nat → Prop) (h : ∃ n, P n) : P (LEAST P) ∧ ∀ m, m < LEAST P → ¬ P m := by
  unfold LEAST
  rw [if_pos h]
  have hex : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
    obtain ⟨n, hn⟩ := h
    induction n using Nat.strongRecOn with
    | _ n ih =>
      by_cases hm : ∃ m, m < n ∧ P m
      · obtain ⟨m, hmn, hpm⟩ := hm
        exact ih m hmn hpm
      · exact ⟨n, hn, fun m hmn hpm => hm ⟨m, hmn, hpm⟩⟩
  exact Classical.epsilon_spec hex

theorem PD_LEAST_eq (P : Nat → Prop) (k : Nat) (hk : P k) (hmin : ∀ m, m < k → ¬ P m) : LEAST P = k := by
  have ⟨h1, h2⟩ := PD_LEAST_spec P ⟨k, hk⟩
  rcases Nat.lt_trichotomy (LEAST P) k with h | h | h
  · exact absurd h1 (hmin _ h)
  · exact h
  · exact absurd hk (h2 _ h)

theorem PD_length_TL {α : Type} (l : List α) : (TL l).length = l.length - 1 := by cases l <;> simp [TL]
theorem PD_TL_eq_cons_length {α : Type} {l : List α} {c : α} {cs : List α} (h : TL l = c :: cs) :
    cs.length + 2 = l.length := by
  cases l <;> simp [TL] at h; subst h; simp
theorem PD_ne_nil_length {α : Type} {l : List α} (h : ¬ l = []) : 0 < l.length := by
  cases l <;> simp_all

/-! TOKENS -/

theorem PD_TOKENS_nil {α : Type} (P : α → Prop) : TOKENS P ([] : List α) = [] := by
  rw [TOKENS]

theorem PD_TOKENS_cons_pos {α : Type} (P : α → Prop) (h : α) (t : List α) (hp : P h) :
    TOKENS P (h :: t) = TOKENS P t := by
  rw [TOKENS]
  have hs : SPLITP P (h :: t) = ([], h :: t) := by simp [SPLITP, hp]
  simp [hs, TL]

theorem PD_TOKENS_cons_neg {α : Type} (P : α → Prop) (h : α) (t : List α) (hp : ¬ P h) :
    TOKENS P (h :: t) = (h :: (SPLITP P t).1) :: TOKENS P (SPLITP P t).2 := by
  rw [TOKENS]
  have hs : SPLITP P (h :: t) = (h :: (SPLITP P t).1, (SPLITP P t).2) := by simp [SPLITP, hp]
  simp [hs]

theorem PD_TOKENS_K {α : Type} [Nonempty α] (P : α → Prop) (X rest : List α) (len : Nat) (d : α)
    (h0 : len = 0 → rest = []) (h1 : len ≠ 0 → ∃ r', rest = d :: r') :
    (if len ≠ 0 ∧ ¬ P d then (X ++ HD (TOKENS P rest)) :: TL (TOKENS P rest)
     else if len ≠ 0 then X :: TOKENS P rest else [X]) =
    (X ++ (SPLITP P rest).1) :: TOKENS P (SPLITP P rest).2 := by
  by_cases hl : len = 0
  · rw [h0 hl]; simp [hl, PD_SPLITP_nil, PD_TOKENS_nil]
  · obtain ⟨r', rfl⟩ := h1 hl
    by_cases hp : P d
    · simp [hl, hp, PD_SPLITP_cons]
    · rw [PD_TOKENS_cons_neg P d r' hp]; simp [hl, hp, PD_SPLITP_cons, HD, TL]

theorem PD_SPLITP_append_sep {α : Type} (P : α → Prop) (x : α) (hx : P x) : ∀ (l1 l2 : List α),
    SPLITP P (l1 ++ x :: l2) = ((SPLITP P l1).1, (SPLITP P l1).2 ++ x :: l2)
  | [], l2 => by simp [SPLITP, hx]
  | h :: t, l2 => by
    by_cases hp : P h
    · simp [SPLITP, hp]
    · simp only [List.cons_append, PD_SPLITP_cons, if_neg hp, PD_SPLITP_append_sep P x hx t l2]

theorem PD_TOKENS_append {α : Type} (P : α → Prop) (x : α) (hx : P x) (l2 : List α) :
    ∀ (n : Nat) (l1 : List α), l1.length ≤ n → TOKENS P (l1 ++ [x] ++ l2) = TOKENS P l1 ++ TOKENS P l2
  | _, [], _ => by simp [PD_TOKENS_nil, PD_TOKENS_cons_pos P x l2 hx]
  | n + 1, a :: t, hl => by
      by_cases hp : P a
      · simp only [List.cons_append]
        rw [PD_TOKENS_cons_pos P a _ hp, PD_TOKENS_cons_pos P a _ hp]
        have := PD_TOKENS_append P x hx l2 n t (by simp at hl; omega)
        simpa using this
      · simp only [List.cons_append]
        rw [PD_TOKENS_cons_neg P a _ hp, PD_TOKENS_cons_neg P a _ hp,
          List.append_assoc, List.singleton_append, PD_SPLITP_append_sep P x hx]
        have := PD_TOKENS_append P x hx l2 n (SPLITP P t).2
          (by have := HOL.Aux.SPLITP_snd_le P t; simp at hl; omega)
        rw [List.append_assoc, List.singleton_append] at this
        rw [this]; rfl
  | 0, _ :: _, hl => by simp at hl

/-! Orders -/

theorem PD_TotOrd_TO {α : Type} (r : α → α → Prop) (hirr : irreflexive r) (htr : transitive r)
    (htri : trichotomous r) : TotOrd (TO_of_LinearOrder r) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold TO_of_LinearOrder
    by_cases h : x = y
    · simp [h]
    · by_cases h' : r x y <;> simp [h, h']
  · unfold TO_of_LinearOrder
    by_cases h : x = y
    · subst h; simp
    · have h' : ¬ y = x := fun e => h e.symm
      rw [if_neg h, if_neg h']
      rcases htri x y with c | c | c
      · have : ¬ r y x := fun c' => hirr x (htr _ _ _ c c')
        simp [c, this]
      · have : ¬ r x y := fun c' => hirr x (htr _ _ _ c' c)
        simp [c, this]
      · exact absurd c h
  · unfold TO_of_LinearOrder
    intro h1 h2
    have hb : r x y := by
      by_cases ha : x = y
      · simp [ha] at h1
      · by_cases hb : r x y
        · exact hb
        · simp [ha, hb] at h1
    have hd : r y z := by
      by_cases ha : y = z
      · simp [ha] at h2
      · by_cases hb : r y z
        · exact hb
        · simp [ha, hb] at h2
    have hxz := htr _ _ _ hb hd
    have hne : ¬ x = z := by intro e; subst e; exact hirr _ (htr _ _ _ hb hd |> fun _ => htr _ _ _ hd hb)
    rw [if_neg hne, if_pos hxz]

end Aux
