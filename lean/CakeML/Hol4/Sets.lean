import CakeML.Hol4.Easy
import CakeML.Prelude.M18Library
import CakeML.Prelude.M19Library
import CakeML.Prelude.IntBitwise
open scoped Hol4
/-! Facts of HOL4's library about words, integers, bits, division, sparse trees and lists, under their HOL4 names.
The statements come from HOL4's own theorems. -/
open Classical HOL
set_option autoImplicit false
namespace Hol4Facts
private theorem AD_iff {α : Type} (l : List α) : ALL_DISTINCT l = l.Nodup := by
  induction l <;> simp_all [ALL_DISTINCT]
private theorem finL {α : Type} (l : List α) : FINITE (LIST_TO_SET l) := of_eq_true (Hol4Base.FINITE_LIST_TO_SET l)
private theorem finEnum {α : Type} {s : α → Prop} (h : FINITE s) : ∃ l : List α, l.Nodup ∧ ∀ x, s x ↔ x ∈ l := by
  induction h with
  | empty => exact ⟨[], by simp, fun x => by simp [EMPTY]⟩
  | insert e s _ ih =>
    obtain ⟨l, hl, h⟩ := ih
    by_cases he : e ∈ l
    · refine ⟨l, hl, fun x => ?_⟩
      simp only [INSERT, h]; grind
    · refine ⟨e :: l, by simp [he, hl], fun x => ?_⟩
      simp only [INSERT, h, List.mem_cons]
private theorem nodup_le {α : Type} : ∀ (l m : List α), l.Nodup → (∀ x, x ∈ l → x ∈ m) → l.length ≤ m.length := by
  intro l; induction l with
  | nil => simp
  | cons a t ih =>
    intro m hn hs
    have ha : a ∈ m := hs a (by simp)
    have := ih (m.erase a) (List.nodup_cons.1 hn).2 (fun x hx => by
      have : x ≠ a := fun e => (List.nodup_cons.1 hn).1 (e ▸ hx)
      exact (List.mem_erase_of_ne this).2 (hs x (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega
private theorem card_eq {α : Type} (s : α → Prop) (l : List α) (hl : l.Nodup) (h : ∀ x, s x ↔ x ∈ l) : CARD s = l.length := by
  have hf : FINITE s := by
    have : s = LIST_TO_SET l := funext fun x => propext (h x)
    rw [this]; exact finL l
  unfold CARD; rw [if_pos hf]
  have ex : ∃ n, ∃ m : List α, ALL_DISTINCT m ∧ (∀ x, s x ↔ x ∈ m) ∧ m.length = n := ⟨_, l, (AD_iff l).symm ▸ hl, h, rfl⟩
  obtain ⟨m, hm, h', e⟩ := Classical.epsilon_spec ex
  rw [AD_iff] at hm
  rw [← e]
  exact Nat.le_antisymm (nodup_le _ _ hm fun x hx => (h x).1 ((h' x).2 hx)) (nodup_le _ _ hl fun x hx => (h' x).1 ((h x).2 hx))
private theorem SNOC_eq {α : Type} (x : α) (l : List α) : SNOC x l = l ++ [x] := by
  induction l <;> simp_all [SNOC]
private theorem GEN_eq {α : Type} (f : Nat → α) (n : Nat) : GENLIST f n = (List.range n).map f := by
  induction n <;> simp_all [GENLIST, SNOC_eq, List.range_succ]
private theorem EL_eq {α : Type} [Nonempty α] (n : Nat) (l : List α) (h : n < l.length) : EL n l = l[n] := by
  induction n generalizing l with
  | zero => cases l with
    | nil => simp at h
    | cons => rfl
  | succ n ih => cases l with
    | nil => simp at h
    | cons a t => simpa [EL, TL] using ih t (by simpa using h)
private theorem REL_len {α β : Type} {f : α → β → Prop} : ∀ {l : List α} {m : List β}, LIST_REL f l m → l.length = m.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [REL_len h.2]
  | [], _ :: _, h => by simp [LIST_REL] at h
  | _ :: _, [], h => by simp [LIST_REL] at h
private theorem REL_app {α β : Type} (f : α → β → Prop) : ∀ (a : List α) (b : List β) (c : List α) (d : List β), a.length = b.length →
    (LIST_REL f (a ++ c) (b ++ d) ↔ LIST_REL f a b ∧ LIST_REL f c d)
  | [], [], c, d, _ => by simp [LIST_REL]
  | x :: a, y :: b, c, d, h => by simp [LIST_REL, REL_app f a b c d (by simpa using h), and_assoc]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
private theorem EVERY_iff {α : Type} (f : α → Prop) (l : List α) : EVERY f l = ∀ x ∈ l, f x := by
  induction l <;> simp_all [EVERY]
-- combin
theorem UPDATE_COMMUTES : ∀ {α β : Type} (f : α → β) (x y : α) (z u : β), ¬x = y → UPDATE x z (UPDATE y u f) = UPDATE y u (UPDATE x z f) := by
  intro α β f x y z u h; funext c; simp only [UPDATE]; grind
-- list
theorem ALL_DISTINCT_CARD_LIST_TO_SET : ∀ {α : Type} (l : List α), ALL_DISTINCT l → CARD (LIST_TO_SET l) = LENGTH l := by
  intro α l h; exact card_eq _ l (AD_iff l ▸ h) fun _ => Iff.rfl
-- list
theorem APPEND_EQ_APPEND : ∀ {α : Type} (l l₁ l₂ l₃ : List α),
  (APPEND l l₁ = APPEND l₂ l₃) = ((∃ (l1 : List α), l = APPEND l₂ l1 ∧ l₃ = APPEND l1 l₁) ∨ ∃ (l1 : List α), l₂ = APPEND l l1 ∧ l₁ = APPEND l1 l₃) := by
  intro α l l₁ l₂ l₃; apply propext
  show l ++ l₁ = l₂ ++ l₃ ↔ _
  rw [List.append_eq_append_iff]
  constructor
  · rintro (⟨a, h, k⟩ | ⟨a, h, k⟩)
    · exact .inr ⟨a, h, k⟩
    · exact .inl ⟨a, h, k⟩
  · rintro (⟨a, h, k⟩ | ⟨a, h, k⟩)
    · exact .inr ⟨a, h, k⟩
    · exact .inl ⟨a, h, k⟩
-- list
theorem APPEND_FRONT_LAST : ∀ {α : Type} [_i : Nonempty α] (l : List α), ¬l = [] → APPEND (FRONT l) [LAST l] = l := by
  intro α _ l h
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih => cases t with
    | nil => rfl
    | cons b t => simpa [FRONT, LAST] using ih (by simp)
-- list
theorem EL_DROP : ∀ {α : Type} [_i : Nonempty α] (n m : Nat) (l : List α), n + m < LENGTH l → EL n (DROP m l) = EL (n + m) l := by
  intro α _ n m l h
  rw [EL_eq _ _ (by simp [LENGTH] at h ⊢; omega), EL_eq _ _ h]; simp [Nat.add_comm]
-- list
theorem EL_GENLIST : ∀ {α : Type} [_i : Nonempty α] (f : Nat → α) (n m : Nat), m < n → EL m (GENLIST f n) = f m := by
  intro α _ f n m h
  rw [EL_eq _ _ (by simp [GEN_eq, h])]; simp [GEN_eq]
-- list
theorem EL_TAKE : ∀ {α : Type} [_i : Nonempty α] (n m : Nat) (l : List α), m < n → EL m (TAKE n l) = EL m l := by
  intro α _ n m l h
  induction m generalizing n l with
  | zero => cases n with
    | zero => omega
    | succ n => cases l <;> rfl
  | succ m ih => cases n with
    | zero => omega
    | succ n => cases l with
      | nil => rfl
      | cons a t => exact ih n t (by omega)
-- list
theorem EVERY2_EVERY : ∀ {α β : Type} (l : List α) (l₁ : List β) (f : α → β → Prop), LIST_REL f l l₁ = (LENGTH l = LENGTH l₁ ∧ EVERY (UNCURRY f) (ZIP (l, l₁))) := by
  intro α β l l₁ f; apply propext
  induction l generalizing l₁ <;> cases l₁ <;> simp_all [LIST_REL, ZIP, EVERY, UNCURRY]
  grind
-- list
theorem EVERY2_mono : ∀ {α β : Type} (f g : α → β → Prop) (l : List α) (l₁ : List β), (∀ (x : α) (y : β), f x y → g x y) → LIST_REL f l l₁ → LIST_REL g l l₁ := by
  intro α β f g l l₁ h
  induction l generalizing l₁ <;> cases l₁ <;> simp_all [LIST_REL]
-- list
theorem EVERY_FLAT : ∀ {α : Type} (f : α → Prop) (l : List (List α)), EVERY f (FLAT l) = EVERY (EVERY f) l := by
  intro α f l; induction l with
  | nil => simp [FLAT, EVERY]
  | cons a t ih =>
    apply propext
    simp only [FLAT, EVERY, ← ih, EVERY_iff, List.mem_append]; grind
-- list
theorem EXISTS_NOT_EVERY : ∀ {α : Type} (f : α → Prop) (l : List α), EXISTS f l = ¬EVERY (fun x => ¬f x) l := by
  intro α f l; apply propext
  induction l with
  | nil => simp [EXISTS, EVERY]
  | cons a t ih => simp only [EXISTS, EVERY, ih]; grind
-- list
theorem FILTER_ALL_DISTINCT : ∀ {α : Type} (f : α → Prop) (l : List α), ALL_DISTINCT l → ALL_DISTINCT (FILTER f l) := by
  intro α f l
  have m : ∀ (l : List α) x, x ∈ FILTER f l → x ∈ l := by
    intro l; induction l with
    | nil => simp [FILTER]
    | cons a t ih => intro x; simp only [FILTER]; split <;> grind
  induction l with
  | nil => simp [FILTER]
  | cons a t ih =>
    simp only [FILTER, ALL_DISTINCT]; intro h; split
    · exact ⟨fun k => h.1 (m _ _ k), ih h.2⟩
    · exact ih h.2
-- list
theorem FILTER_EQ_ID : ∀ {α : Type} (f : α → Prop) (l : List α), (FILTER f l = l) = EVERY f l := by
  intro α f l; apply propext
  have len : ∀ (l : List α), (FILTER f l).length ≤ l.length := by
    intro l; induction l with
    | nil => simp [FILTER]
    | cons a t ih => simp only [FILTER]; split <;> simp <;> omega
  induction l with
  | nil => simp [FILTER, EVERY]
  | cons a t ih =>
    simp only [FILTER, EVERY]; split
    · simp_all
    · rename_i h
      refine ⟨fun k => ?_, fun k => absurd k.1 h⟩
      have := len t; rw [k] at this; simp at this; omega
-- list
theorem FOLDL_SNOC : ∀ {α β : Type} (f : β → α → β) (x : β) (y : α) (l : List α), FOLDL f x (SNOC y l) = f (FOLDL f x l) y := by
  intros; simp [SNOC_eq]
-- list
theorem FRONT_SNOC : ∀ {α : Type} (x : α) (l : List α), FRONT (SNOC x l) = l := by
  intro α x l
  induction l with
  | nil => rfl
  | cons a t ih => cases t with
    | nil => rfl
    | cons b t => simpa [SNOC, FRONT] using ih
-- list
theorem GENLIST_CONG : ∀ {α : Type} (n m : Nat) (f g : Nat → α), (n = m ∧ ∀ (k : Nat), k < m → f k = g k) → GENLIST f n = GENLIST g m := by
  rintro α n m f g ⟨rfl, h⟩
  simp only [GEN_eq]; exact List.map_congr_left fun k hk => h k (List.mem_range.1 hk)
-- list
theorem GENLIST_CONS : ∀ {α : Type} (f : Nat → α) (n : Nat), GENLIST f (Nat.succ n) = f 0 :: GENLIST (f ∘ Nat.succ) n := by
  intro α f n; simp [GEN_eq, List.range_succ_eq_map]
-- list
theorem LAST_SNOC : ∀ {α : Type} [_i : Nonempty α] (x : α) (l : List α), LAST (SNOC x l) = x := by
  intro α _ x l
  induction l with
  | nil => rfl
  | cons a t ih => cases t with
    | nil => rfl
    | cons b t => simpa [SNOC, LAST] using ih
-- list
theorem LENGTH_EQ_NUM_compute : ∀ {α : Type},
  (∀ (l : List α), (LENGTH l = 0) = (l = [])) ∧
    (∀ (l : List α) (n : Nat), (LENGTH l = n + (n + 1)) = ∃ (x : α), ∃ (l₁ : List α), LENGTH l₁ = n + (n + 1) - 1 ∧ l = x :: l₁) ∧
      (∀ (l : List α) (n : Nat), (LENGTH l = n + (n + 2)) = ∃ (x : α), ∃ (l₁ : List α), LENGTH l₁ = n + (n + 1) ∧ l = x :: l₁) ∧
        ∀ (l : List α) (n m : Nat), (LENGTH l = n + m) = ∃ (l₁ : List α), ∃ (l₂ : List α), LENGTH l₁ = n ∧ LENGTH l₂ = m ∧ l = APPEND l₁ l₂ := by
  intro α
  have c : ∀ (l : List α) (k : Nat), (l.length = k + 1) = ∃ x, ∃ l₁ : List α, l₁.length = k ∧ l = x :: l₁ := by
    intro l k; apply propext; cases l with
    | nil => simp
    | cons a t =>
      refine ⟨fun h => ⟨a, t, by simpa using h, rfl⟩, ?_⟩
      rintro ⟨x, l₁, h, e⟩; cases e; simp [h]
  refine ⟨fun l => by simp, fun l n => ?_, fun l n => c l (n + (n + 1)), fun l n m => ?_⟩
  · exact c l (n + n)
  · apply propext
    constructor
    · intro h
      exact ⟨l.take n, l.drop n, by simp [h], by simp [h], by simp⟩
    · rintro ⟨a, b, h, k, rfl⟩; simp [h, k]
-- list
theorem LENGTH_GENLIST : ∀ {α : Type} (f : Nat → α) (n : Nat), LENGTH (GENLIST f n) = n := by
  intro α f n; simp [GEN_eq]
-- list
theorem LIST_EQ_REWRITE : ∀ {α : Type} [_i : Nonempty α] (l l₁ : List α), (l = l₁) = (LENGTH l = LENGTH l₁ ∧ ∀ (n : Nat), n < LENGTH l → EL n l = EL n l₁) := by
  intro α _ l l₁; apply propext
  refine ⟨by rintro rfl; simp, fun ⟨h, k⟩ => List.ext_getElem h fun n a b => ?_⟩
  rw [← EL_eq n l a, ← EL_eq n l₁ b]; exact k n a
-- list
theorem LIST_REL_APPEND : ∀ {α β : Type} (f : α → β → Prop) (l : List α) (l₁ : List β) (l₂ : List α) (l₃ : List β),
  (LIST_REL f l l₁ ∧ LIST_REL f l₂ l₃) = (LIST_REL f (APPEND l l₂) (APPEND l₁ l₃) ∧ LENGTH l = LENGTH l₁ ∧ LENGTH l₂ = LENGTH l₃) := by
  intro α β f l l₁ l₂ l₃; apply propext
  constructor
  · rintro ⟨h, k⟩
    exact ⟨(REL_app f _ _ _ _ (REL_len h)).2 ⟨h, k⟩, REL_len h, REL_len k⟩
  · rintro ⟨h, e, _⟩
    exact (REL_app f _ _ _ _ e).1 h
-- list
theorem LIST_REL_APPEND_suff : ∀ {α β : Type} (f : α → β → Prop) (l : List α) (l₁ : List β) (l₂ : List α) (l₃ : List β),
  LIST_REL f l l₁ ∧ LIST_REL f l₂ l₃ → LIST_REL f (APPEND l l₂) (APPEND l₁ l₃) := by
  rintro α β f l l₁ l₂ l₃ ⟨h, k⟩
  exact (REL_app f _ _ _ _ (REL_len h)).2 ⟨h, k⟩
-- list
theorem LIST_REL_MEM_IMP : ∀ {α β : Type} (l : List α) (l₁ : List β) (f : α → β → Prop) (x : α),
  LIST_REL f l l₁ ∧ IN x (LIST_TO_SET l) → ∃ (y : β), IN y (LIST_TO_SET l₁) ∧ f x y := by
  rintro α β l l₁ f x ⟨h, m⟩
  simp only [IN, LIST_TO_SET] at *
  induction l generalizing l₁ with
  | nil => simp at m
  | cons a t ih => cases l₁ with
    | nil => simp [LIST_REL] at h
    | cons b u =>
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨b, by simp, h.1⟩
      · obtain ⟨y, p, q⟩ := ih u h.2 m
        exact ⟨y, List.mem_cons_of_mem _ p, q⟩
-- list
theorem LIST_REL_SPLIT2 : ∀ {α β : Type} (f : β → α → Prop) (l l₁ : List α) (l₂ : List β),
  LIST_REL f l₂ (APPEND l₁ l) = ∃ (l₃ : List β), ∃ (l1 : List β), l₂ = APPEND l₃ l1 ∧ LIST_REL f l₃ l₁ ∧ LIST_REL f l1 l := by
  intro α β f l l₁ l₂; apply propext
  constructor
  · intro h
    have e := REL_len h
    simp at e
    have a : (l₂.take l₁.length).length = l₁.length := by simp; omega
    rw [← List.take_append_drop l₁.length l₂] at h
    exact ⟨_, _, (List.take_append_drop _ _).symm, (REL_app f _ _ _ _ a).1 h⟩
  · rintro ⟨a, b, rfl, h, k⟩
    exact (REL_app f _ _ _ _ (REL_len h)).2 ⟨h, k⟩
-- list
theorem LIST_REL_ind : ∀ {α β : Type} (f : α → β → Prop) (g : List α → List β → Prop),
  (g [] [] ∧ ∀ (x : α) (y : β) (l : List α) (l₁ : List β), f x y ∧ g l l₁ → g (x :: l) (y :: l₁)) →
    ∀ (l : List α) (l₁ : List β), LIST_REL f l l₁ → g l l₁ := by
  rintro α β f g ⟨b, s⟩ l
  induction l with
  | nil => intro m h; cases m with
    | nil => exact b
    | cons => simp [LIST_REL] at h
  | cons a t ih => intro m h; cases m with
    | nil => simp [LIST_REL] at h
    | cons y u => exact s _ _ _ _ ⟨h.1, ih u h.2⟩
-- list
theorem LIST_TO_SET_MAP : ∀ {α β : Type} (f : α → β) (l : List α), LIST_TO_SET (MAP f l) = IMAGE f (LIST_TO_SET l) := by
  intro α β f l; funext y; apply propext
  simp only [LIST_TO_SET, IMAGE, List.mem_map]
  exact ⟨fun ⟨a, h, e⟩ => ⟨a, e.symm, h⟩, fun ⟨a, e, h⟩ => ⟨a, h, e.symm⟩⟩
-- list
theorem LUPDATE_DEF : ∀ {α : Type},
  (∀ (x : α) (n : Nat), LUPDATE x n [] = []) ∧
    ∀ (x : α) (n : Nat) (y : α) (l : List α), LUPDATE x n (y :: l) = if n = 0 then x :: l else y :: LUPDATE x (PRE n) l := by
  intro α; refine ⟨fun x n => by cases n <;> rfl, fun x n y l => ?_⟩
  cases n <;> simp [LUPDATE, PRE]
-- list
theorem MAP_SNOC : ∀ {α β : Type} (f : α → β) (x : α) (l : List α), MAP f (SNOC x l) = SNOC (f x) (MAP f l) := by
  intros; simp [SNOC_eq]
-- list
theorem MAP_TL : ∀ {α β : Type} (l : List α) (f : α → β), MAP f (TL l) = TL (MAP f l) := by
  intro α β l f; cases l <;> rfl
-- list
theorem MEM_LUPDATE_E : ∀ {α : Type} (l : List α) (x y : α) (n : Nat), IN x (LIST_TO_SET (LUPDATE y n l)) → x = y ∨ IN x (LIST_TO_SET l) := by
  intro α l x y n
  simp only [IN, LIST_TO_SET]
  induction l generalizing n with
  | nil => cases n <;> simp [LUPDATE]
  | cons a t ih => cases n with
    | zero => simp [LUPDATE]; grind
    | succ n =>
      simp only [LUPDATE, List.mem_cons]
      rintro (h | h)
      · exact .inr (.inl h)
      · rcases ih n h with h | h
        · exact .inl h
        · exact .inr (.inr h)
-- list
theorem TAKE_LENGTH_TOO_LONG : ∀ {α : Type} (l : List α) (n : Nat), LENGTH l ≤ n → TAKE n l = l := by
  intro α l n h; exact List.take_of_length_le h
-- pred_set
theorem CARD_COUNT : ∀ (n : Nat), CARD (count n) = n := by
  intro n
  rw [card_eq (count n) (List.range n) List.nodup_range (fun x => by simp [count])]; simp
-- pred_set
theorem CARD_UNION_DISJOINT : ∀ {α : Type} (f g : α → Prop), FINITE f ∧ FINITE g ∧ DISJOINT f g → CARD (UNION f g) = CARD f + CARD g := by
  rintro α f g ⟨h, k, d⟩
  obtain ⟨a, ha, ea⟩ := finEnum h
  obtain ⟨b, hb, eb⟩ := finEnum k
  rw [card_eq f a ha ea, card_eq g b hb eb, card_eq (UNION f g) (a ++ b) ?_ (fun x => by simp [UNION, ea, eb]), List.length_append]
  refine List.nodup_append.2 ⟨ha, hb, fun x hx y hy e => ?_⟩
  subst e
  have : INTER f g x := ⟨(ea x).2 hx, (eb x).2 hy⟩
  rw [d] at this; exact this
-- pred_set
theorem FINITE_COUNT : ∀ (n : Nat), FINITE (count n) := by
  intro n
  have : count n = LIST_TO_SET (List.range n) := funext fun x => by simp [count, LIST_TO_SET]
  rw [this]; exact finL _
-- pred_set
theorem INFINITE_NUM_UNIV : ¬FINITE (UNIV : Nat → Prop) := by
  intro h
  obtain ⟨l, _, e⟩ := finEnum h
  have := nodup_le (List.range (l.length + 1)) l List.nodup_range (fun x _ => (e x).1 trivial)
  simp at this; omega
-- pred_set
theorem INJ_CARD : ∀ {α β : Type} (f : α → β) (g : α → Prop) (h : β → Prop), INJ f g h ∧ FINITE h → CARD g ≤ CARD h := by
  rintro α β f g h ⟨⟨i1, i2⟩, fh⟩
  obtain ⟨b, hb, eb⟩ := finEnum fh
  have fg : FINITE g := by
    have key : ∀ (b : List β) (g : α → Prop), (∀ x, g x → f x ∈ b) → (∀ x y, g x → g y → f x = f y → x = y) → FINITE g := by
      intro b; induction b with
      | nil => intro g m _; exact Hol4Base.FINITE_sub .empty _ fun x hx => by simpa using m x hx
      | cons c t ih =>
        intro g m inj
        have r := ih (fun x => g x ∧ f x ≠ c) (fun x hx => (List.mem_cons.1 (m x hx.1)).resolve_left hx.2)
          (fun x y a b => inj x y a.1 b.1)
        by_cases ex : ∃ a, g a ∧ f a = c
        · obtain ⟨a, ga, fa⟩ := ex
          refine Hol4Base.FINITE_sub (.insert a _ r) _ fun x hx => ?_
          by_cases q : f x = c
          · exact .inl (inj x a hx ga (q.trans fa.symm))
          · exact .inr ⟨hx, q⟩
        · exact Hol4Base.FINITE_sub r _ fun x hx => ⟨hx, fun q => ex ⟨x, hx, q⟩⟩
    exact key b g (fun x hx => (eb _).1 (i1 x hx)) i2
  obtain ⟨a, ha, ea⟩ := finEnum fg
  rw [card_eq g a ha ea, card_eq h b hb eb]
  have hn : (a.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun hx hy ne e => ne (i2 _ _ ((ea _).2 hx) ((ea _).2 hy) e)) ha
  have := nodup_le (a.map f) b hn (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (eb _).1 (i1 x ((ea x).2 hx)))
  simpa using this
-- pred_set
theorem INJ_SUBSET : ∀ {α β : Type} (f : α → β) (g : α → Prop) (h : β → Prop) (f1 : α → Prop) (f2 : β → Prop), INJ f g h ∧ SUBSET f1 g ∧ SUBSET h f2 → INJ f f1 f2 := by
  rintro α β f g h f1 f2 ⟨⟨i1, i2⟩, s, t⟩
  exact ⟨fun x hx => t _ (i1 x (s x hx)), fun x y a b => i2 x y (s x a) (s y b)⟩
-- pred_set
theorem INSERT_SING_UNION : ∀ {α : Type} (f : α → Prop) (x : α), INSERT x f = UNION (INSERT x EMPTY) f := by
  intro α f x; funext y; simp [INSERT, UNION, EMPTY]
-- pred_set
theorem PHP : ∀ {α β : Type} (f : α → β) (g : α → Prop) (h : β → Prop), FINITE h ∧ CARD h < CARD g → ¬INJ f g h := by
  rintro α β f g h ⟨fh, lt⟩ i
  exact absurd (INJ_CARD f g h ⟨i, fh⟩) (by omega)
-- pred_set
theorem SUBSET_FINITE_I : ∀ {α : Type} (f g : α → Prop), FINITE f ∧ SUBSET g f → FINITE g := by
  rintro α f g ⟨h, s⟩; exact Hol4Base.FINITE_sub h _ s
-- pred_set
theorem SUBSET_INSERT_RIGHT : ∀ {α : Type} (x : α) (f g : α → Prop), SUBSET f g → SUBSET f (INSERT x g) := by
  intro α x f g h y hy; exact .inr (h y hy)
-- pred_set
theorem SUBSET_INTER : ∀ {α : Type} (f g h : α → Prop), SUBSET f (INTER g h) = (SUBSET f g ∧ SUBSET f h) := by
  intro α f g h; apply propext
  exact ⟨fun k => ⟨fun x hx => (k x hx).1, fun x hx => (k x hx).2⟩, fun k x hx => ⟨k.1 x hx, k.2 x hx⟩⟩
-- pred_set
theorem UNION_DEF : ∀ {α : Type} (f g : α → Prop), UNION f g = GSPEC fun (x : α) => (x, IN x f ∨ IN x g) := by
  intro α f g; funext v; simp [UNION, GSPEC, IN]
-- rich_list
theorem DROP_EL_CONS : ∀ {α : Type} [_i : Nonempty α] (l : List α) (n : Nat), n < LENGTH l → DROP n l = EL n l :: DROP (n + 1) l := by
  intro α _ l n h; rw [EL_eq n l h]; exact List.drop_eq_getElem_cons h
-- rich_list
theorem DROP_REPLICATE : ∀ {α : Type} (x : α) (n m : Nat), DROP m (REPLICATE n x) = REPLICATE (n - m) x := by
  intro α x n m
  have e : ∀ k, REPLICATE k x = List.replicate k x := by
    intro k; induction k <;> simp_all [REPLICATE, List.replicate_succ]
  simp [e]
-- rich_list
theorem EL_CONS : ∀ {α : Type} [_i : Nonempty α] (n : Nat), 0 < n → ∀ (x : α) (l : List α), EL n (x :: l) = EL (PRE n) l := by
  intro α _ n h x l
  cases n with
  | zero => omega
  | succ n => rfl
-- rich_list
theorem LUPDATE_APPEND2 : ∀ {α : Type} (l l₁ : List α) (n : Nat) (x : α), LENGTH l ≤ n → LUPDATE x n (APPEND l l₁) = APPEND l (LUPDATE x (n - LENGTH l) l₁) := by
  intro α l l₁ n x
  induction l generalizing n with
  | nil => simp
  | cons a t ih =>
    intro h; cases n with
    | zero => simp at h
    | succ n => simpa [LUPDATE, Nat.succ_sub_succ] using ih n (by simpa using h)
-- rich_list
theorem MAX_LIST_MEM : ∀ (l : List Nat), ¬l = [] → IN (MAX_LIST l) (LIST_TO_SET l) := by
  intro l; simp only [IN, LIST_TO_SET]
  induction l with
  | nil => simp
  | cons a t ih =>
    intro _; cases t with
    | nil => simp [MAX_LIST, MAX]
    | cons b u =>
      have h := ih (by simp)
      rw [MAX_LIST]; simp only [MAX]; split
      · exact List.mem_cons_of_mem _ h
      · exact List.mem_cons_self
-- rich_list
theorem SNOC_EL_TAKE : ∀ {α : Type} [_i : Nonempty α] (n : Nat) (l : List α), n < LENGTH l → SNOC (EL n l) (TAKE n l) = TAKE (Nat.succ n) l := by
  intro α _ n l h; rw [EL_eq n l h, SNOC_eq]; exact (List.take_succ_eq_append_getElem h).symm
-- rich_list
theorem SPLITP_APPEND : ∀ {α : Type} (f : α → Prop) (l l₁ : List α),
  SPLITP f (APPEND l l₁) =
    if EXISTS f l then (Prod.fst (SPLITP f l), APPEND (Prod.snd (SPLITP f l)) l₁) else (APPEND l (Prod.fst (SPLITP f l₁)), Prod.snd (SPLITP f l₁)) := by
  intro α f l l₁
  induction l with
  | nil => simp [EXISTS]
  | cons a t ih =>
    by_cases h : f a
    · simp [SPLITP, EXISTS, h]
    · simp only [APPEND] at ih
      simp only [APPEND, List.cons_append, SPLITP, EXISTS, h, if_false, false_or, ih]
      split <;> rfl
-- rich_list
theorem SPLITP_LENGTH : ∀ {α : Type} (f : α → Prop) (l : List α), LENGTH (Prod.fst (SPLITP f l)) + LENGTH (Prod.snd (SPLITP f l)) = LENGTH l := by
  intro α f l
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [LENGTH] at ih ⊢
    simp only [SPLITP]; split
    · simp
    · simp only [List.length_cons]; omega
-- rich_list
theorem map_replicate : ∀ {α β : Type} (f : α → β) (n : Nat) (x : α), MAP f (REPLICATE n x) = REPLICATE n (f x) := by
  intro α β f n x; induction n <;> simp_all [REPLICATE]
-- HOL4 marks these with `[simp]`
attribute [hol_ss] EL_GENLIST FRONT_SNOC LAST_SNOC CARD_COUNT INFINITE_NUM_UNIV SUBSET_INTER DROP_REPLICATE
end Hol4Facts
