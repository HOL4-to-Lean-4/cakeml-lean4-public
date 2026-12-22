/-
  Auxiliary lemmas (part A) relating the HOL4 library definitions of the Prelude
  to Lean core / Batteries functions. Only helper lemmas, all in namespace `Aux`.
-/
import CakeML.Prelude.Core
import CakeML.Prelude.List
import CakeML.Prelude.PredSet
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Toto
import CakeML.Prelude.String
import CakeML.Prelude.Int
import CakeML.Prelude.Words
import CakeML.Prelude.Sptree
import CakeML.Prelude.Llist
import CakeML.Prelude.SetSep
import CakeML.Prelude.Real
import CakeML.Prelude.Ieee
import Batteries.Data.List.Perm
import Batteries.Data.List.Lemmas
open Classical

namespace Aux
open HOL

/-! ## lists -/

theorem EVERY_iff {α : Type} (P : α → Prop) (l : List α) : EVERY P l ↔ ∀ x ∈ l, P x := by
  induction l with
  | nil => simp [EVERY]
  | cons a l ih => simp [EVERY, ih]

theorem EXISTS_iff {α : Type} (P : α → Prop) (l : List α) : EXISTS P l ↔ ∃ x ∈ l, P x := by
  induction l with
  | nil => simp [EXISTS]
  | cons a l ih => simp [EXISTS, ih]

theorem FILTER_eq {α : Type} (P : α → Prop) (l : List α) :
    FILTER P l = l.filter (fun x => decide (P x)) := by
  induction l with
  | nil => simp [FILTER]
  | cons a l ih => by_cases h : P a <;> simp [FILTER, h, ih]

theorem EL_zero {α : Type} [Nonempty α] (x : α) (l : List α) : EL 0 (x :: l) = x := by
  simp [EL, HD]

theorem EL_succ {α : Type} [Nonempty α] (n : Nat) (x : α) (l : List α) : EL (n + 1) (x :: l) = EL n l := by
  simp [EL, TL]

theorem EL_eq {α : Type} [Nonempty α] : ∀ (n : Nat) (l : List α) (h : n < l.length), EL n l = l[n]
  | 0, x :: l, _ => by simp [EL, HD]
  | n + 1, x :: l, h => by
    rw [EL_succ]; simp at h; rw [EL_eq n l (by omega)]; simp

theorem EL_cons_if {α : Type} [Nonempty α] (n : Nat) (x : α) (l : List α) :
    EL n (x :: l) = if n = 0 then x else EL (n - 1) l := by
  cases n with
  | zero => simp [EL_zero]
  | succ n => simp [EL_succ]

theorem HD_cons {α : Type} [Nonempty α] (x : α) (l : List α) : HD (x :: l) = x := rfl

theorem SNOC_eq {α : Type} (x : α) (l : List α) : SNOC x l = l ++ [x] := by
  induction l with
  | nil => simp [SNOC]
  | cons a l ih => simp [SNOC, ih]

theorem GENLIST_eq {α : Type} (f : Nat → α) (n : Nat) : GENLIST f n = (List.range n).map f := by
  induction n with
  | zero => simp [GENLIST]
  | succ n ih => simp [GENLIST, SNOC_eq, ih, List.range_succ]

theorem length_GENLIST {α : Type} (f : Nat → α) (n : Nat) : (GENLIST f n).length = n := by
  simp [GENLIST_eq]

theorem REPLICATE_eq {α : Type} (n : Nat) (x : α) : REPLICATE n x = List.replicate n x := by
  induction n with
  | zero => simp [REPLICATE]
  | succ n ih => simp [REPLICATE, ih, List.replicate_succ]

theorem FLAT_eq {α : Type} (l : List (List α)) : FLAT l = l.flatten := by
  induction l with
  | nil => simp [FLAT]
  | cons a l ih => simp [FLAT, ih]

theorem SUM_eq (l : List Nat) : SUM l = l.sum := by
  induction l with
  | nil => simp [SUM]
  | cons a l ih => simp [SUM, ih]

theorem ALL_DISTINCT_iff {α : Type} (l : List α) : ALL_DISTINCT l ↔ l.Nodup := by
  induction l with
  | nil => simp [ALL_DISTINCT]
  | cons a l ih => simp [ALL_DISTINCT, ih]

theorem LIST_REL_iff {α β : Type} (R : α → β → Prop) :
    ∀ (l1 : List α) (l2 : List β), LIST_REL R l1 l2 ↔
      ∃ h : l1.length = l2.length, ∀ (i : Nat) (hi : i < l1.length), R l1[i] (l2[i]'(h ▸ hi))
  | [], [] => by simp [LIST_REL]
  | [], _ :: _ => by simp [LIST_REL]
  | _ :: _, [] => by simp [LIST_REL]
  | a :: l1, b :: l2 => by
    simp only [LIST_REL, LIST_REL_iff R l1 l2, List.length_cons]
    constructor
    · rintro ⟨hab, hl, hr⟩
      refine ⟨by omega, fun i hi => ?_⟩
      cases i with
      | zero => simpa using hab
      | succ i => simpa using hr i (by omega)
    · rintro ⟨hl, hr⟩
      refine ⟨by simpa using hr 0 (by omega), by omega, fun i hi => ?_⟩
      simpa using hr (i + 1) (by omega)

theorem LIST_REL_length {α β : Type} (R : α → β → Prop) :
    ∀ (l1 : List α) (l2 : List β), LIST_REL R l1 l2 → l1.length = l2.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [LIST_REL] at h
  | _ :: _, [], h => by simp [LIST_REL] at h
  | _ :: l1, _ :: l2, h => by simp [LIST_REL] at h; simp [LIST_REL_length R l1 l2 h.2]

theorem LIST_REL_snoc {α β : Type} (A : α → β → Prop) (x : α) (y : β) :
    ∀ (a : List α) (b : List β), LIST_REL A (a ++ [x]) (b ++ [y]) ↔ LIST_REL A a b ∧ A x y
  | [], [] => by simp [LIST_REL]
  | [], c :: b => by cases b <;> simp [LIST_REL]
  | u :: a, [] => by cases a <;> simp [LIST_REL]
  | u :: a, c :: b => by simp [LIST_REL, LIST_REL_snoc A x y a b, and_assoc]

theorem DISJOINT_iff {α : Type} (s t : set α) : DISJOINT s t ↔ ∀ z, ¬ (s z ∧ t z) := by
  constructor
  · intro h z hz; have := congrFun h z; simp only [INTER, EMPTY] at this; exact this ▸ hz
  · intro h; funext z; simp only [INTER, EMPTY]; exact propext ⟨fun hz => h z hz, False.elim⟩

theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun a b hab e => hab (hf a b e)) h

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ]
    refine List.nodup_cons.2 ⟨?_, nodup_map_inj _ (fun a b h => Fin.succ_inj.1 h) ih⟩
    simp [Fin.succ_ne_zero]

theorem perm_ext_iff_of_nodup {α : Type} {l₁ l₂ : List α} (d₁ : l₁.Nodup) (d₂ : l₂.Nodup) :
    l₁.Perm l₂ ↔ ∀ a, a ∈ l₁ ↔ a ∈ l₂ := by
  constructor
  · intro h a; exact h.mem_iff
  · intro h
    rw [List.perm_iff_count]; intro a
    rw [d₁.count, d₂.count]; simp only [h a]

theorem isPREFIX_iff {α : Type} : ∀ (l1 l2 : List α), isPREFIX l1 l2 ↔ l1 <+: l2
  | [], _ => by simp [isPREFIX]
  | _ :: _, [] => by simp [isPREFIX]
  | a :: l1, b :: l2 => by simp [isPREFIX, isPREFIX_iff l1 l2, List.cons_prefix_cons]

theorem LUPDATE_eq {α : Type} (e : α) : ∀ (n : Nat) (l : List α), LUPDATE e n l = l.set n e
  | _, [] => by simp [LUPDATE]
  | 0, _ :: l => by simp [LUPDATE]
  | n + 1, x :: l => by simp [LUPDATE, LUPDATE_eq e n l]

theorem oEL_eq {α : Type} : ∀ (n : Nat) (l : List α), oEL n l = l[n]?
  | _, [] => by simp [oEL]
  | 0, _ :: _ => by simp [oEL]
  | n + 1, _ :: l => by simp [oEL, oEL_eq n l]

theorem ZIP_eq {α β : Type} : ∀ (a : List α) (b : List β), ZIP (a, b) = a.zip b
  | [], _ => by simp [ZIP]
  | _ :: _, [] => by simp [ZIP]
  | x :: a, y :: b => by simp [ZIP, ZIP_eq a b]

theorem MAPi_eq {α β : Type} : ∀ (f : Nat → α → β) (l : List α), MAPi f l = l.mapIdx f
  | _, [] => by simp [MAPi]
  | f, x :: l => by simp [MAPi, MAPi_eq _ l, List.mapIdx_cons]

theorem COUNT_LIST_eq (n : Nat) : COUNT_LIST n = List.range n := by
  induction n with
  | zero => simp [COUNT_LIST]
  | succ n ih => simp [COUNT_LIST, ih, List.range_succ_eq_map]

theorem REV_eq {α : Type} : ∀ (l acc : List α), REV l acc = l.reverse ++ acc
  | [], acc => by simp [REV]
  | x :: l, acc => by simp [REV, REV_eq l]

theorem FRONT_eq {α : Type} : ∀ (l : List α), FRONT l = l.dropLast
  | [] => by simp [FRONT]
  | [_] => by simp [FRONT]
  | a :: b :: l => by simp [FRONT, FRONT_eq (b :: l)]

theorem LAST_eq {α : Type} [Nonempty α] : ∀ (l : List α) (h : l ≠ []), LAST l = l.getLast h
  | [a], _ => by simp [LAST]
  | a :: b :: l, _ => by simp [LAST, LAST_eq (b :: l) (by simp)]

theorem LAST_cons_cons {α : Type} [Nonempty α] (a b : α) (l : List α) : LAST (a :: b :: l) = LAST (b :: l) := rfl

theorem MAX_LIST_eq (l : List Nat) : MAX_LIST l = l.foldr max 0 := by
  induction l with
  | nil => simp [MAX_LIST]
  | cons a l ih => simp only [MAX_LIST, ih, MAX, List.foldr_cons]; split <;> omega

theorem MAX_eq (m n : Nat) : MAX m n = max m n := by simp only [MAX]; split <;> omega
theorem MIN_eq (m n : Nat) : MIN m n = min m n := by simp only [MIN]; split <;> omega

theorem FILTER_eq_replicate {α : Type} (x : α) (l : List α) :
    FILTER (fun y => x = y) l = List.replicate (l.count x) x := by
  induction l with
  | nil => simp [FILTER]
  | cons a l ih =>
    by_cases h : x = a
    · subst h; simp [FILTER, ih, List.replicate_succ]
    · have : (a == x) = false := by simp; exact fun h' => h h'.symm
      simp [FILTER, h, ih, List.count_cons, this]

theorem PERM_iff {α : Type} (l1 l2 : List α) : PERM l1 l2 ↔ l1.Perm l2 := by
  rw [List.perm_iff_count]
  simp only [PERM, FILTER_eq_replicate]
  constructor
  · intro h a; have := congrArg List.length (h a); simpa using this
  · intro h a; rw [h a]

theorem LIST_TO_SET_mem {α : Type} (l : List α) (x : α) : LIST_TO_SET l x ↔ x ∈ l := Iff.rfl

theorem set_mem {α : Type} (s : set α) (x : α) : (x ∈ s) = s x := rfl

theorem set_ext {α : Type} {s t : set α} (h : ∀ x, s x ↔ t x) : s = t :=
  funext fun x => propext (h x)

/-! ## finite sets, CARD, SUM_IMAGE -/

theorem FINITE_of_list {α : Type} : ∀ (l : List α) (s : set α), (∀ x, s x ↔ x ∈ l) → FINITE s
  | [], s, h => by
    have : s = EMPTY := set_ext fun x => by simp [h, EMPTY]
    subst this; exact FINITE.empty
  | a :: l, s, h => by
    have : s = INSERT a (fun x => x ∈ l) := set_ext fun x => by simp [h, INSERT]
    subst this; exact FINITE.insert _ _ (FINITE_of_list l _ (fun x => Iff.rfl))

theorem FINITE_list {α : Type} {s : set α} (h : FINITE s) : ∃ l : List α, l.Nodup ∧ ∀ x, s x ↔ x ∈ l := by
  induction h with
  | empty => exact ⟨[], by simp, fun x => by simp [EMPTY]⟩
  | insert e s _ ih =>
    obtain ⟨l, hn, hl⟩ := ih
    by_cases he : e ∈ l
    · exact ⟨l, hn, fun x => by
        simp only [INSERT]; constructor
        · rintro (rfl | hx); exact he; exact (hl x).1 hx
        · intro hx; exact Or.inr ((hl x).2 hx)⟩
    · exact ⟨e :: l, List.nodup_cons.2 ⟨he, hn⟩, fun x => by simp [INSERT, hl]⟩

theorem FINITE_iff {α : Type} (s : set α) : FINITE s ↔ ∃ l : List α, ∀ x, s x ↔ x ∈ l := by
  constructor
  · intro h; obtain ⟨l, _, hl⟩ := FINITE_list h; exact ⟨l, hl⟩
  · rintro ⟨l, hl⟩; exact FINITE_of_list l s hl

theorem nodup_enum_perm {α : Type} {s : set α} {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (e1 : ∀ x, s x ↔ x ∈ l1) (e2 : ∀ x, s x ↔ x ∈ l2) : l1.Perm l2 :=
  (perm_ext_iff_of_nodup h1 h2).2 fun x => by rw [← e1, ← e2]

theorem CARD_eq {α : Type} (s : set α) (l : List α) (hn : l.Nodup) (hl : ∀ x, s x ↔ x ∈ l) :
    CARD s = l.length := by
  have hf : FINITE s := FINITE_of_list l s hl
  unfold CARD; rw [if_pos hf]
  have hex : ∃ n, ∃ l : List α, ALL_DISTINCT l ∧ (∀ x, s x ↔ x ∈ l) ∧ l.length = n :=
    ⟨l.length, l, (ALL_DISTINCT_iff l).2 hn, hl, rfl⟩
  obtain ⟨l', hd', hl', hlen'⟩ := Classical.epsilon_spec hex
  rw [← hlen']
  exact (nodup_enum_perm ((ALL_DISTINCT_iff l').1 hd') hn hl' hl).length_eq

theorem SUM_perm {l1 l2 : List Nat} (h : l1.Perm l2) : SUM l1 = SUM l2 := by
  rw [SUM_eq, SUM_eq]; exact List.Perm.sum_nat h

theorem SUM_IMAGE_eq {α : Type} (f : α → Nat) (s : set α) (l : List α) (hn : l.Nodup)
    (hl : ∀ x, s x ↔ x ∈ l) : SUM_IMAGE f s = SUM (l.map f) := by
  have hf : FINITE s := FINITE_of_list l s hl
  unfold SUM_IMAGE; rw [if_pos hf]
  have hex : ∃ n, ∃ l : List α, ALL_DISTINCT l ∧ (∀ x, s x ↔ x ∈ l) ∧ SUM (l.map f) = n :=
    ⟨_, l, (ALL_DISTINCT_iff l).2 hn, hl, rfl⟩
  obtain ⟨l', hd', hl', hlen'⟩ := Classical.epsilon_spec hex
  rw [← hlen']
  exact SUM_perm ((nodup_enum_perm ((ALL_DISTINCT_iff l').1 hd') hn hl' hl).map f)

theorem dimindex_fin (n : Nat) (h : 1 ≤ n) : dimindex (Fin n) = n := by
  have hl : ∀ x, (UNIV : set (Fin n)) x ↔ x ∈ List.finRange n := fun x => by simp [UNIV]
  unfold dimindex
  rw [if_pos (FINITE_of_list _ _ hl), CARD_eq _ _ (nodup_finRange n) hl]
  simp only [List.length_finRange]; omega

theorem dimindex_pos (α : Type) : 1 ≤ dimindex α := by
  unfold dimindex; split <;> omega

theorem le_SUM_of_mem {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ SUM l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [SUM]; rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem SORTED_iff {α : Type} (R : α → α → Prop) :
    ∀ l : List α, SORTED R l ↔ ∀ i (h : i + 1 < l.length), R (l[i]'(by omega)) l[i+1]
  | [] => by simp [SORTED]
  | [a] => by simp [SORTED]
  | a :: b :: l => by
    rw [SORTED, SORTED_iff R (b :: l)]
    constructor
    · rintro ⟨hab, h⟩ i hi
      cases i with
      | zero => simpa using hab
      | succ i => simpa using h i (by simp at hi ⊢; omega)
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
      simpa using h (i + 1) (by simp at hi ⊢; omega)

theorem inj_of_nodup_map {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, x, _, hx, _, _ => by simp at hx
  | a :: l, h, x, y, hx, hy, hxy => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    obtain ⟨h1, h2⟩ := h
    rw [List.mem_cons] at hx hy
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · rw [hx, hy]
      · subst hx; exact absurd ⟨y, hy, hxy.symm⟩ h1
    · rcases hy with hy | hy
      · subst hy; exact absurd ⟨x, hx, hxy⟩ h1
      · exact inj_of_nodup_map f h2 x y hx hy hxy

/-- A duplicate-free list contained in a list that is not longer is a permutation of it. -/
theorem perm_of_nodup_subset_length {α : Type} {l1 l2 : List α} (hn : l1.Nodup) (hs : ∀ x ∈ l1, x ∈ l2)
    (hl : l2.length ≤ l1.length) : l1.Perm l2 :=
  (List.subperm_of_subset hn hs).perm_of_length_le hl

theorem length_le_of_nodup_subset {α : Type} {l1 l2 : List α} (hn : l1.Nodup) (hs : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length :=
  (List.subperm_of_subset hn hs).length_le

theorem fmap_ext {α β : Type} {f g : fmap α β} (h : ∀ x, f.look x = g.look x) : f = g := by
  cases f; cases g; simp only [fmap.mk.injEq]; funext x; exact h x

theorem EVEN_iff (n : Nat) : EVEN n ↔ n % 2 = 0 := by
  induction n with
  | zero => simp [EVEN]
  | succ n ih => simp only [EVEN, ih]; omega

theorem ODD_iff (n : Nat) : ODD n ↔ n % 2 = 1 := by
  induction n with
  | zero => simp [ODD]
  | succ n ih => simp only [ODD, ih]; omega

theorem OPTION_MAP_eq {α β : Type} (f : α → β) (o : Option α) : OPTION_MAP f o = o.map f := by
  cases o <;> rfl

theorem eq_nil_or_snoc {α : Type} (l : List α) : l = [] ∨ ∃ l' b, l = l' ++ [b] := by
  rcases List.eq_nil_or_concat l with h | ⟨l', b, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨l', b, by simpa using h⟩

/-! ## alists and finite maps -/

theorem ALOOKUP_cons {α β : Type} (a : α) (b : β) (t : List (α × β)) (q : α) :
    ALOOKUP ((a, b) :: t) q = if a = q then some b else ALOOKUP t q := rfl

theorem ALOOKUP_append {α β : Type} (l1 l2 : List (α × β)) (x : α) :
    ALOOKUP (l1 ++ l2) x = (ALOOKUP l1 x).or (ALOOKUP l2 x) := by
  induction l1 with
  | nil => simp [ALOOKUP]
  | cons p l1 ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = x <;> simp [ALOOKUP, h, ih]

theorem ALOOKUP_none_iff {α β : Type} (l : List (α × β)) (x : α) :
    ALOOKUP l x = none ↔ x ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [ALOOKUP]
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = x
    · subst h; simp [ALOOKUP]
    · simp [ALOOKUP, h, ih, Ne.symm h]

theorem ALOOKUP_some_mem {α β : Type} (l : List (α × β)) (x : α) (v : β) (h : ALOOKUP l x = some v) :
    (x, v) ∈ l := by
  induction l with
  | nil => simp [ALOOKUP] at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hx : a = x
    · subst hx; simp [ALOOKUP] at h; subst h; simp
    · simp [ALOOKUP, hx] at h; exact List.mem_cons_of_mem _ (ih h)

theorem ALOOKUP_map_pair {α β : Type} (g : α → β) (l : List α) (k : α) :
    ALOOKUP (l.map (fun x => (x, g x))) k = if k ∈ l then some (g k) else none := by
  induction l with
  | nil => simp [ALOOKUP]
  | cons a l ih =>
    simp only [List.map_cons, ALOOKUP, ih, List.mem_cons]
    by_cases h : a = k
    · subst h; simp
    · simp [h, Ne.symm h]

theorem look_FUPDATE {α β : Type} (f : fmap α β) (p : α × β) (x : α) :
    (FUPDATE f p).look x = if x = p.1 then some p.2 else f.look x := rfl

theorem look_FUPDATE_LIST {α β : Type} (l : List (α × β)) (f : fmap α β) (x : α) :
    (FUPDATE_LIST f l).look x = (ALOOKUP l.reverse x).or (f.look x) := by
  induction l generalizing f with
  | nil => simp [FUPDATE_LIST, ALOOKUP]
  | cons p l ih =>
    have : FUPDATE_LIST f (p :: l) = FUPDATE_LIST (FUPDATE f p) l := rfl
    rw [this, ih, look_FUPDATE]
    obtain ⟨a, b⟩ := p
    simp only [List.reverse_cons, ALOOKUP_append, ALOOKUP]
    cases ALOOKUP l.reverse x with
    | some v => simp
    | none =>
      by_cases h : x = a
      · subst h; simp
      · simp [h, Ne.symm h]

theorem look_DRESTRICT {α β : Type} (f : fmap α β) (r : set α) (x : α) :
    (DRESTRICT f r).look x = if r x then f.look x else none := rfl

theorem look_FUNION {α β : Type} (f g : fmap α β) (x : α) :
    (FUNION f g).look x = (f.look x).or (g.look x) := by
  show (match f.look x with | some y => some y | none => g.look x) = _
  cases f.look x <;> rfl

theorem look_alist_to_fmap {α β : Type} (l : List (α × β)) (x : α) :
    (alist_to_fmap l).look x = ALOOKUP l x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    show (FUPDATE (alist_to_fmap l) (a, b)).look x = _
    rw [look_FUPDATE, ih]; by_cases h : x = a
    · subst h; simp [ALOOKUP]
    · simp [ALOOKUP, h, Ne.symm h]

theorem FDOM_iff {α β : Type} (f : fmap α β) (x : α) : FDOM f x ↔ ∃ v, f.look x = some v := by
  unfold FDOM; cases f.look x <;> simp

theorem FAPPLY_of_look {α β : Type} [Nonempty β] (f : fmap α β) (x : α) (v : β) (h : f.look x = some v) :
    FAPPLY f x = v := by
  unfold FAPPLY; rw [h]

theorem SUBMAP_iff {α β : Type} [Nonempty β] (f g : fmap α β) :
    SUBMAP f g ↔ ∀ x v, f.look x = some v → g.look x = some v := by
  unfold SUBMAP
  constructor
  · intro h x v hv
    have := h x ((FDOM_iff _ _).2 ⟨v, hv⟩)
    obtain ⟨w, hw⟩ := (FDOM_iff _ _).1 this.1
    rw [FAPPLY_of_look _ _ _ hv, FAPPLY_of_look _ _ _ hw] at this
    rw [hw, ← this.2]
  · intro h x hx
    obtain ⟨v, hv⟩ := (FDOM_iff _ _).1 hx
    have hg := h x v hv
    exact ⟨(FDOM_iff _ _).2 ⟨v, hg⟩, by rw [FAPPLY_of_look _ _ _ hv, FAPPLY_of_look _ _ _ hg]⟩

/-! ## LEAST, LOG2 -/

theorem exists_least (P : Nat → Prop) (h : ∃ n, P n) : ∃ k, P k ∧ ∀ m, m < k → ¬ P m := by
  apply Classical.byContradiction; intro hne
  have key : ∀ n, ∀ m, m ≤ n → ¬ P m := by
    intro n
    induction n with
    | zero => intro m hm hp; apply hne; exact ⟨m, hp, fun k hk => by omega⟩
    | succ n ih =>
      intro m hm hp
      by_cases hmn : m ≤ n
      · exact ih m hmn hp
      · apply hne; exact ⟨m, hp, fun k hk hk' => ih k (by omega) hk'⟩
  obtain ⟨n, hn⟩ := h; exact key n n (Nat.le_refl _) hn

theorem LEAST_spec (P : Nat → Prop) (h : ∃ n, P n) : P (LEAST P) ∧ ∀ m, m < LEAST P → ¬ P m := by
  unfold LEAST; rw [if_pos h]
  exact Classical.epsilon_spec (exists_least P h)

theorem LEAST_eq (P : Nat → Prop) (n : Nat) (h : P n ∧ ∀ m, m < n → ¬ P m) : LEAST P = n := by
  have ⟨h1, h2⟩ := LEAST_spec P ⟨n, h.1⟩
  rcases Nat.lt_trichotomy (LEAST P) n with hl | he | hg
  · exact absurd h1 (h.2 _ hl)
  · exact he
  · exact absurd h.1 (h2 _ hg)

theorem pow_unique {a b m : Nat} (ha1 : 2 ^ a ≤ m) (ha2 : m < 2 ^ (a + 1)) (hb1 : 2 ^ b ≤ m)
    (hb2 : m < 2 ^ (b + 1)) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
    omega
  · exact h
  · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) h
    omega

theorem LOG2_eq (m k : Nat) (h1 : 2 ^ k ≤ m) (h2 : m < 2 ^ (k + 1)) : LOG2 m = k := by
  have hm : 0 < m := Nat.lt_of_lt_of_le (Nat.two_pow_pos k) h1
  unfold LOG2 LOG; rw [if_pos ⟨by omega, hm⟩]
  have hex : ∃ k, 2 ^ k ≤ m ∧ m < 2 ^ (k + 1) := ⟨k, h1, h2⟩
  obtain ⟨e1, e2⟩ := Classical.epsilon_spec hex
  exact pow_unique e1 e2 h1 h2

theorem LOG2_eq_log2 (m : Nat) (hm : 0 < m) : LOG2 m = m.log2 :=
  LOG2_eq m _ (Nat.log2_self_le (by omega)) Nat.lt_log2_self

theorem dimindex_8 : dimindex (Fin 8) = 8 := dimindex_fin 8 (by omega)
theorem dimindex_32 : dimindex (Fin 32) = 32 := dimindex_fin 32 (by omega)
theorem dimindex_64 : dimindex (Fin 64) = 64 := dimindex_fin 64 (by omega)

end Aux
