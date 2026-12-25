import CakeML.Candle.Overloading.Syntax.HolSyntaxRenamingTyvar
import CakeML.Prelude.ParserSizes
import CakeML.Aux.M15PartA.Ascending

noncomputable section
open Classical
namespace Aux.M15PartA
open HOL
open overloading_holSyntax

theorem node_cases (x : Node) (h : is_const_or_type x) :
    (∃ t, x = Sum.inl t) ∨ ∃ c t, x = Sum.inr (Const c t) := by
  cases x with
  | inl t => exact Or.inl ⟨t, rfl⟩
  | inr t =>
    cases t <;> simp_all [is_const_or_type]

theorem node_welltyped (x : Node) (h : is_const_or_type x) : ISR x → welltyped (OUTR x) := by
  rcases node_cases x h with ⟨t, rfl⟩ | ⟨c, t, rfl⟩
  · simp [ISR]
  · exact fun _ => ⟨t, has_type.const⟩

theorem every_mem {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp [EVERY]
  | cons x xs ih => simp [EVERY, ih]

theorem mem_filter {α : Type} (P : α → Prop) (xs : List α) (x : α) :
    x ∈ FILTER P xs ↔ x ∈ xs ∧ P x := by
  induction xs with
  | nil => simp [FILTER]
  | cons a xs ih =>
    by_cases h : P a <;> by_cases he : x = a <;> simp_all [FILTER]

theorem filter_nil {α : Type} (P : α → Prop) (xs : List α) :
    FILTER P xs = [] ↔ EVERY (fun x => ¬ P x) xs := by
  induction xs with
  | nil => simp [FILTER, EVERY]
  | cons a xs ih => by_cases h : P a <;> simp_all [FILTER, EVERY]

theorem filter_nonempty {α : Type} (P : α → Prop) (xs : List α) :
    FILTER P xs ≠ [] ↔ EXISTS P xs := by
  induction xs with
  | nil => simp [FILTER, EXISTS]
  | cons a xs ih => by_cases h : P a <;> simp [FILTER, EXISTS, h, ih]

theorem filter_pairs {α β : Type} (P : α → β → Prop) (a : α) (xs : List β) :
    FILTER (fun p : α × β => P p.1 p.2) (xs.map (fun b => (a,b))) =
      (FILTER (P a) xs).map (fun b => (a,b)) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => by_cases h : P a b <;> simp [FILTER, h, ih]

theorem exists_not_every {α : Type} (P : α → Prop) (xs : List α) :
    ¬ EXISTS P xs ↔ EVERY (fun x => ¬ P x) xs := by
  induction xs <;> simp_all [EXISTS, EVERY]

theorem nrc_split {α : Type} (R : α → α → Prop) (m n : Nat) (x y : α) :
    NRC R (m+n) x y ↔ ∃ z, NRC R m x z ∧ NRC R n z y := by
  induction m generalizing x with
  | zero => simp [NRC]
  | succ m ih =>
    simp only [Nat.succ_add, NRC, ih]
    constructor
    · rintro ⟨z, hx, w, hz, hy⟩
      exact ⟨w, ⟨z, hx, hz⟩, hy⟩
    · rintro ⟨w, ⟨z, hx, hz⟩, hy⟩
      exact ⟨z, hx, w, hz, hy⟩

theorem finite_list {α : Type} (xs : List α) : FINITE (LIST_TO_SET xs) := by
  induction xs with
  | nil =>
    have he : LIST_TO_SET ([] : List α) = EMPTY := by
      funext x; exact propext (by simp [LIST_TO_SET, EMPTY])
    rw [he]; exact FINITE.empty
  | cons a xs ih =>
    have he : LIST_TO_SET (a::xs) = INSERT a (LIST_TO_SET xs) := by
      funext x
      exact propext (by simp [LIST_TO_SET, INSERT])
    rw [he]
    exact FINITE.insert a _ ih

theorem distinct_map_filter {α β : Type} (f : α → β) (P : α → Prop) (xs : List α) :
    ALL_DISTINCT (xs.map f) → ALL_DISTINCT ((FILTER P xs).map f) := by
  induction xs with
  | nil => simp [FILTER, ALL_DISTINCT]
  | cons a xs ih =>
    intro h
    change (¬ f a ∈ xs.map f) ∧ ALL_DISTINCT (xs.map f) at h
    by_cases hp : P a
    · simp only [FILTER, hp, if_pos, List.map_cons, ALL_DISTINCT]
      refine ⟨?_, ih h.2⟩
      rintro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      exact h.1 (List.mem_map.mpr ⟨b, (mem_filter P xs b).mp hb |>.1, he⟩)
    · simpa [FILTER, hp] using ih h.2

theorem el_mem {α : Type} [Nonempty α] (xs : List α) (i : Nat)
    (h : i < xs.length) : EL i xs ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => simp [EL, HD]
    | succ i => exact List.mem_cons_of_mem a (ih i (by simpa using h))

theorem el_take {α : Type} [Nonempty α] (xs : List α) (i k : Nat) (h : i < k) :
    EL i (xs.take k) = EL i xs := by
  induction k generalizing xs i with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      cases i with
      | zero => rfl
      | succ i => exact ih xs i (by omega)

theorem take_append_el {α : Type} [Nonempty α] (n : Nat) (xs : List α) (h : xs.length = n+1) :
    xs = TAKE n xs ++ [EL n xs] := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons => simp at h
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      change a::xs = a::(TAKE n xs ++ [EL n xs])
      exact congrArg (List.cons a) (ih xs (by simpa only [List.length_cons] using Nat.succ.inj h))

theorem el_drop {α : Type} [Nonempty α] (xs : List α) (i k : Nat) :
    EL i (xs.drop k) = EL (k+i) xs := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil =>
      have hn (j : Nat) : EL j ([] : List α) = HD ([] : List α) := by
        induction j <;> simp_all [EL, TL]
      simp [hn]
    | cons a xs => simpa [Nat.succ_add, EL, TL] using ih xs

theorem el_map {α β : Type} [Nonempty α] [Nonempty β] (f : α → β) (xs : List α)
    (i : Nat) (h : i < xs.length) : EL i (xs.map f) = f (EL i xs) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

theorem last_el {α : Type} [Nonempty α] (xs : List α) (h : xs ≠ []) :
    LAST xs = EL (xs.length-1) xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs => simpa [LAST, EL, TL] using ih (by simp)

theorem last_map {α β : Type} [Nonempty α] [Nonempty β] (f : α → β) (xs : List α) (h : xs ≠ []) :
    LAST (xs.map f) = f (LAST xs) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih => cases xs <;> simp_all [LAST]

theorem last_mem {α : Type} [Nonempty α] (xs : List α) (h : xs ≠ []) : LAST xs ∈ xs := by
  rw [last_el xs h]
  apply el_mem
  cases xs <;> simp_all

theorem nub_mem {α : Type} (xs : List α) (a : α) : a ∈ HOL.nub xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [HOL.nub]
  | cons x xs ih =>
    by_cases hx : x ∈ xs <;> by_cases ha : a = x <;> simp_all [HOL.nub]

theorem nub_distinct {α : Type} (xs : List α) (h : ALL_DISTINCT xs) : HOL.nub xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [ALL_DISTINCT] at h; simp [HOL.nub, h.1, ih h.2]

theorem singleton_of_length_one {α : Type} (xs : List α) (h : xs.length = 1) : ∃ a, xs = [a] := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    cases xs with
    | nil => exact ⟨a, rfl⟩
    | cons b xs => simp at h

theorem el_append_left {α : Type} [Nonempty α] (xs ys : List α) (i : Nat)
    (h : i < xs.length) : EL i (xs ++ ys) = EL i xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

theorem el_append_right {α : Type} [Nonempty α] (xs ys : List α) (i : Nat) :
    EL (xs.length+i) (xs ++ ys) = EL i ys := by
  induction xs with
  | nil => simp
  | cons a xs ih => simpa only [List.length_cons, Nat.succ_add, List.cons_append, EL, TL] using ih

theorem choose_prefix {α : Type} [Nonempty α] (P : Nat → α → Prop) (n : Nat)
    (h : ∀ i, i < n → ∃ x, P i x) :
    ∃ xs : List α, xs.length = n ∧ ∀ i, i < n → P i (EL i xs) := by
  induction n with
  | zero => exact ⟨[],rfl,by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨xs,hl,hp⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨x,hx⟩ := h n (by omega)
    refine ⟨xs ++ [x],by simp [hl],?_⟩
    intro i hi
    by_cases hin : i < n
    · rw [el_append_left xs [x] i (by omega)]
      exact hp i hin
    · have he : i = n := by omega
      subst i
      have hel := el_append_right xs [x] 0
      simp only [Nat.add_zero] at hel
      rw [← hl,hel]
      simpa only [hl] using hx

theorem distinct_map_of_inj_on {α β : Type} (f : α → β) (xs : List α)
    (hn : ALL_DISTINCT xs) (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    ALL_DISTINCT (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    refine ⟨?_, ih hn.2 (fun x hx y hy => hf x (by simp [hx]) y (by simp [hy]))⟩
    rintro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact hn.1 (hf b (by simp [hb]) a (by simp) he ▸ hb)

open _root_.Aux.M5PartC _root_.Aux.M6PartB

theorem mem_flat {α : Type} (x : α) (xs : List (List α)) :
    x ∈ FLAT xs ↔ ∃ ys ∈ xs, x ∈ ys := by
  induction xs with
  | nil => simp [FLAT]
  | cons a xs ih => simp [FLAT, ih]

theorem take_infinite {α : Type} (k : Nat) (ll : llist α) (h : ¬ LFINITE ll) :
    ∃ xs, LTAKE k ll = some xs ∧ xs.length = k := by
  induction k generalizing ll with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    rcases splitLL ll with rfl | ⟨a, t, rfl⟩
    · exact (h .nil).elim
    · obtain ⟨xs, hx, hl⟩ := ih t (fun ht => h (.cons a t ht))
      exact ⟨a::xs, by rw [takeCons, hx]; rfl, by simp [hl]⟩

theorem take_length_rel {α : Type} {ll : llist α} {n : Nat} (h : llength_rel ll n) :
    ∀ k, k ≤ n → ∃ xs, LTAKE k ll = some xs ∧ xs.length = k := by
  induction h with
  | nil =>
    intro k hk
    have he : k = 0 := by omega
    subst k
    exact ⟨[], rfl, rfl⟩
  | cons a n t _ ih =>
    intro k hk
    cases k with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ k =>
      obtain ⟨xs, hx, hl⟩ := ih k (by omega)
      exact ⟨a::xs, by rw [takeCons, hx]; rfl, by simp [hl]⟩

theorem length_rel_finite {α : Type} (ll : llist α) (h : LFINITE ll) :
    ∃ n, llength_rel ll n := by
  induction h with
  | nil => exact ⟨0, .nil⟩
  | cons a t _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n+1, .cons a n t hn⟩

theorem take_finite {α : Type} (k : Nat) (ll : llist α)
    (h : LFINITE ll) (hk : k ≤ THE (LLENGTH ll)) :
    ∃ xs, LTAKE k ll = some xs ∧ xs.length = k := by
  have he := Classical.epsilon_spec (length_rel_finite ll h)
  simp only [LLENGTH, if_pos h, THE] at hk
  exact take_length_rel he k hk

theorem take_nth {α : Type} [Nonempty α] (k : Nat) (ll : llist α) (xs : List α)
    (ht : LTAKE k ll = some xs) : ∀ i, i < k → LNTH i ll = some (EL i xs) := by
  induction k generalizing ll xs with
  | zero => intro i hi; omega
  | succ k ih =>
    rcases splitLL ll with rfl | ⟨a,t,rfl⟩
    · have hn : LHD (LNIL : llist α) = none := nilRep 0
      simp [LTAKE, hn] at ht
    · rw [takeCons] at ht
      cases he : LTAKE k t with
      | none => simp [he] at ht
      | some ys =>
        have hx : a::ys = xs := Option.some.inj (by simpa [he] using ht)
        subst xs
        intro i hi
        cases i with
        | zero => exact nthHead a t
        | succ i => simpa only [nthCons, EL, TL] using ih t ys he i (by omega)

theorem take_every {α : Type} (k : Nat) (ll : llist α) (xs : List α) (P : α → Prop)
    (ht : LTAKE k ll = some xs) (hp : HOL.llist.every P ll) : EVERY P xs := by
  induction k generalizing ll xs with
  | zero => have hx : [] = xs := Option.some.inj ht; subst xs; trivial
  | succ k ih =>
    rcases splitLL ll with rfl | ⟨a,t,rfl⟩
    · have hn : LHD (LNIL : llist α) = none := nilRep 0
      simp [LTAKE, hn] at ht
    · rw [takeCons] at ht
      cases he : LTAKE k t with
      | none => simp [he] at ht
      | some ys =>
        have hx : a::ys = xs := Option.some.inj (by simpa [he] using ht)
        subst xs
        exact ⟨hp 0 a (nthHead a t), ih t ys he (fun i x hx => hp (i+1) x ((nthCons a t i).trans hx))⟩

theorem drop_infinite {α : Type} (k : Nat) (ll : llist α) (h : ¬ LFINITE ll) :
    ∃ t, LDROP k ll = some t ∧ ¬ LFINITE t ∧ ∀ i, LNTH i t = LNTH (k+i) ll := by
  induction k generalizing ll with
  | zero => exact ⟨ll, rfl, h, fun i => by simp⟩
  | succ k ih =>
    rcases splitLL ll with rfl | ⟨a,t,rfl⟩
    · exact (h .nil).elim
    · obtain ⟨u, hu, hi, hn⟩ := ih t (fun ht => h (.cons a t ht))
      refine ⟨u, ?_, hi, ?_⟩
      · simpa only [LDROP, tlCons, OPTION_MAP, OPTION_JOIN] using hu
      · intro i
        rw [Nat.succ_add, nthCons, hn]

theorem take_truncate {α : Type} (k l : Nat) (ll : llist α) (xs : List α)
    (ht : LTAKE l ll = some xs) (hk : k ≤ l) : LTAKE k ll = some (xs.take k) := by
  induction k generalizing l ll xs with
  | zero => rfl
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rcases splitLL ll with rfl | ⟨a,t,rfl⟩
      · have hn : LHD (LNIL : llist α) = none := nilRep 0
        simp [LTAKE, hn] at ht
      · rw [takeCons] at ht ⊢
        cases he : LTAKE l t with
        | none => simp [he] at ht
        | some ys =>
          have hx : a::ys = xs := Option.some.inj (by simpa [he] using ht)
          subst xs
          rw [ih l t ys he (by omega)]
          rfl

theorem drop_of_take {α : Type} (k : Nat) (ll : llist α) (xs : List α)
    (ht : LTAKE k ll = some xs) :
    ∃ t, LDROP k ll = some t ∧ ∀ i, LNTH i t = LNTH (k+i) ll := by
  induction k generalizing ll xs with
  | zero => exact ⟨ll, rfl, fun i => by simp⟩
  | succ k ih =>
    rcases splitLL ll with rfl | ⟨a,t,rfl⟩
    · have hn : LHD (LNIL : llist α) = none := nilRep 0
      simp [LTAKE, hn] at ht
    · rw [takeCons] at ht
      cases he : LTAKE k t with
      | none => simp [he] at ht
      | some ys =>
        obtain ⟨u, hu, hn⟩ := ih t ys he
        refine ⟨u, ?_, ?_⟩
        · simpa only [LDROP, tlCons, OPTION_MAP, OPTION_JOIN] using hu
        · intro i; rw [Nat.succ_add, nthCons, hn]

theorem take_snoc {α : Type} (k : Nat) (ll : llist α) (xs : List α)
    (ht : LTAKE (k+1) ll = some xs) :
    ∃ ys a, LTAKE k ll = some ys ∧ LNTH k ll = some a ∧ xs = ys ++ [a] := by
  induction k generalizing ll xs with
  | zero =>
    rcases splitLL ll with rfl | ⟨a,t,rfl⟩
    · have hn : LHD (LNIL : llist α) = none := nilRep 0
      simp [LTAKE, hn] at ht
    · have ht' : some [a] = some xs := by
        rw [takeCons] at ht
        exact ht
      have hx : [a] = xs := Option.some.inj ht'
      exact ⟨[], a, rfl, nthHead a t, hx.symm⟩
  | succ k ih =>
    rcases splitLL ll with rfl | ⟨a,t,rfl⟩
    · have hn : LHD (LNIL : llist α) = none := nilRep 0
      simp [LTAKE, hn] at ht
    · rw [takeCons] at ht
      cases he : LTAKE (k+1) t with
      | none => simp [he] at ht
      | some zs =>
        obtain ⟨ys, b, hy, hb, hz⟩ := ih t zs he
        have hx : a::zs = xs := Option.some.inj (by simpa [he] using ht)
        refine ⟨a::ys, b, by rw [takeCons, hy]; rfl, (nthCons a t k).trans hb, ?_⟩
        rw [← hx, hz]
        rfl

theorem take_drop {α : Type} (k i : Nat) (ll : llist α) (xs : List α)
    (ht : LTAKE (i+k) ll = some xs) :
    ∃ t, LDROP k ll = some t ∧ LTAKE i t = some (xs.drop k) := by
  induction k generalizing ll xs with
  | zero => exact ⟨ll, rfl, by simpa using ht⟩
  | succ k ih =>
    rcases splitLL ll with rfl | ⟨a,t,rfl⟩
    · have hn : LHD (LNIL : llist α) = none := nilRep 0
      simp [Nat.add_succ, LTAKE, hn] at ht
    · rw [Nat.add_succ, takeCons] at ht
      cases he : LTAKE (i+k) t with
      | none => simp [he] at ht
      | some ys =>
        obtain ⟨u, hu, hn⟩ := ih t ys he
        have hx : a::ys = xs := Option.some.inj (by simpa [he] using ht)
        refine ⟨u, ?_, ?_⟩
        · simpa only [LDROP, tlCons, OPTION_MAP, OPTION_JOIN] using hu
        · simpa only [← hx, List.drop_succ_cons] using hn

open overloading_holSyntaxExtra mlstring

theorem card_cover {α : Type} (s : HOL.set α) (xs : List α) (hf : FINITE s)
    (hc : ∀ x, s x → x ∈ xs) : CARD s ≤ xs.length := by
  obtain ⟨ys, hn, hy⟩ := _root_.Aux.FINITE_list hf
  rw [_root_.Aux.CARD_eq s ys hn hy]
  exact _root_.Aux.length_le_of_nodup_subset hn (fun x hx => hc x ((hy x).mpr hx))

theorem card_union {α : Type} (s t : HOL.set α) (hs : FINITE s) (ht : FINITE t) :
    FINITE (UNION s t) ∧ CARD (UNION s t) ≤ CARD s + CARD t := by
  obtain ⟨xs, hn, hx⟩ := _root_.Aux.FINITE_list hs
  obtain ⟨ys, hm, hy⟩ := _root_.Aux.FINITE_list ht
  have he : ∀ x, UNION s t x ↔ x ∈ xs ++ ys := fun x => by
    simp only [UNION, List.mem_append, hx, hy]
  have hf := _root_.Aux.FINITE_of_list (xs ++ ys) (UNION s t) he
  refine ⟨hf, ?_⟩
  rw [_root_.Aux.CARD_eq s xs hn hx, _root_.Aux.CARD_eq t ys hm hy]
  simpa only [List.length_append] using card_cover (UNION s t) (xs ++ ys) hf (fun x => (he x).mp)

theorem card_unions {α : Type} (xs : List (HOL.set α)) (hf : ∀ s ∈ xs, FINITE s) :
    FINITE (BIGUNION (LIST_TO_SET xs)) ∧
      CARD (BIGUNION (LIST_TO_SET xs)) ≤ SUM (MAP CARD xs) := by
  induction xs with
  | nil =>
    have he : BIGUNION (LIST_TO_SET ([] : List (HOL.set α))) = EMPTY := by
      funext x; apply propext; simp [BIGUNION,LIST_TO_SET,EMPTY]
    rw [he]
    exact ⟨FINITE.empty, by rw [_root_.Aux.CARD_eq EMPTY [] (by simp) (by simp [EMPTY])]; exact Nat.le_refl _⟩
  | cons s xs ih =>
    obtain ⟨ht,hbound⟩ := ih (fun t ht => hf t (by simp [ht]))
    have he : BIGUNION (LIST_TO_SET (s::xs)) = UNION s (BIGUNION (LIST_TO_SET xs)) := by
      funext x
      apply propext
      simp only [BIGUNION,LIST_TO_SET,List.mem_cons,UNION]
      constructor
      · rintro ⟨t, rfl | ht, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨t,ht,hx⟩
      · rintro (hx | ⟨t,ht,hx⟩)
        · exact ⟨s,Or.inl rfl,hx⟩
        · exact ⟨t,Or.inr ht,hx⟩
    rw [he]
    obtain ⟨hfin, hle⟩ := card_union s _ (hf s (by simp)) ht
    exact ⟨hfin, Nat.le_trans hle (by simpa only [MAP,List.map_cons,SUM] using Nat.add_le_add_left hbound (CARD s))⟩

theorem sum_bound {α : Type} (f : α → Nat) (xs : List α) (n : Nat)
    (h : ∀ x ∈ xs, f x ≤ n) : SUM (MAP f xs) ≤ xs.length * n := by
  induction xs with
  | nil => simp [MAP,SUM]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [MAP] at ht
    simp only [MAP,List.map_cons,SUM,List.length_cons,Nat.succ_mul]
    omega

theorem sum_bound_strict {α : Type} (f : α → Nat) (xs : List α) (n : Nat)
    (h : ∀ x ∈ xs, f x ≤ n) (e : α) (he : e ∈ xs) (hlt : f e < n) :
    SUM (MAP f xs) < xs.length * n := by
  induction xs with
  | nil => simp at he
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := sum_bound f xs n (fun y hy => h y (by simp [hy]))
    simp only [MAP] at ht
    simp only [MAP,List.map_cons,SUM,List.length_cons,Nat.succ_mul]
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · have hstrict := ih (fun y hy => h y (by simp [hy])) he
      simp only [MAP] at hstrict
      omega

theorem card_tyvars_subst (s : Subst) (t : type)
    (h : ∀ a, MEM a (tyvars t) → (tyvars (TYPE_SUBST s (Tyvar a))).length ≤ 1) :
    CARD (LIST_TO_SET (tyvars (TYPE_SUBST s t))) ≤ CARD (LIST_TO_SET (tyvars t)) := by
  obtain ⟨xs, hn, hx⟩ := _root_.Aux.FINITE_list (finite_list (tyvars t))
  let f := fun a => tyvars (TYPE_SUBST s (Tyvar a))
  have hlen : ∀ ys : List mlstring, (∀ a ∈ ys, (f a).length ≤ 1) →
      (FLAT (ys.map f)).length ≤ ys.length := by
    intro ys
    induction ys with
    | nil => simp [FLAT]
    | cons a ys ih =>
      intro hall
      have ha := hall a (by simp)
      have ht := ih (fun b hb => hall b (by simp [hb]))
      simp only [List.map_cons, FLAT, List.flatten_cons, List.length_append, List.length_cons]
      omega
  have hc : ∀ b, LIST_TO_SET (tyvars (TYPE_SUBST s t)) b → b ∈ FLAT (xs.map f) := by
    intro b hb
    rw [tyvars_TYPE_SUBST] at hb
    obtain ⟨a,ha,hb⟩ := hb
    exact (mem_flat b _).mpr ⟨f a, List.mem_map_of_mem ((hx a).mp ha),
      by simpa only [f,TYPE_SUBST] using hb⟩
  have hbound := card_cover _ _ (finite_list (tyvars (TYPE_SUBST s t))) hc
  rw [_root_.Aux.CARD_eq _ xs hn hx]
  exact Nat.le_trans hbound (hlen xs (fun a ha => h a ((hx a).mpr ha)))

theorem filter_ne_length {α : Type} (xs : List α) (a : α) (ha : a ∈ xs) :
    (xs.filter (fun b => decide (b ≠ a))).length < xs.length := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    by_cases he : b = a
    · subst b
      simpa only [List.filter_cons, ne_eq, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] using Nat.lt_succ_of_le (List.length_filter_le _ xs)
    · have hm : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm he)
      simpa [he] using Nat.succ_lt_succ (ih hm)

theorem flat_length_bound {α β : Type} (f : α → List β) (xs : List α)
    (h : ∀ x ∈ xs, (f x).length ≤ 1) : (FLAT (xs.map f)).length ≤ xs.length := by
  induction xs with
  | nil => simp [FLAT]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, FLAT, List.flatten_cons, List.length_append, List.length_cons]
    omega

theorem card_tyvars_loss (s : Subst) (t : type)
    (h : ∀ a, MEM a (tyvars t) → (tyvars (TYPE_SUBST s (Tyvar a))).length ≤ 1)
    (a : mlstring) (ha : MEM a (tyvars t))
    (hloss : tyvars (TYPE_SUBST s (Tyvar a)) = [] ∨
      ∃ b, MEM b (tyvars t) ∧ b ≠ a ∧ TYPE_SUBST s (Tyvar a) = TYPE_SUBST s (Tyvar b)) :
    CARD (LIST_TO_SET (tyvars (TYPE_SUBST s t))) < CARD (LIST_TO_SET (tyvars t)) := by
  let xs := (tyvars t).filter (fun b => decide (b ≠ a))
  let f := fun b => tyvars (TYPE_SUBST s (Tyvar b))
  have hc : ∀ y, LIST_TO_SET (tyvars (TYPE_SUBST s t)) y → y ∈ FLAT (xs.map f) := by
    intro y hy
    rw [tyvars_TYPE_SUBST] at hy
    obtain ⟨b, hb, hy⟩ := hy
    have hy' : y ∈ f b := by simpa only [f, TYPE_SUBST] using hy
    apply (mem_flat y _).mpr
    by_cases he : b = a
    · subst b
      rcases hloss with hz | ⟨c, hc, hca, heq⟩
      · simp only [f, hz, List.not_mem_nil] at hy'
      · refine ⟨f c, List.mem_map_of_mem ?_, ?_⟩
        · simp [xs, hc, hca, MEM] at *
        · simpa only [f, heq] using hy'
    · refine ⟨f b, List.mem_map_of_mem ?_, hy'⟩
      simp [xs, hb, he, MEM] at *
  have hcard := card_cover _ _ (finite_list (tyvars (TYPE_SUBST s t))) hc
  have hlen := flat_length_bound f xs (fun b hb => h b (List.mem_filter.mp hb).1)
  have hlt := filter_ne_length (tyvars t) a ha
  rw [_root_.Aux.CARD_eq (LIST_TO_SET (tyvars t)) (tyvars t) (( _root_.Aux.ALL_DISTINCT_iff _).mp
    (overloading_holSyntaxExtra.tyvars_ALL_DISTINCT t)) (fun _ => Iff.rfl)]
  exact Nat.lt_of_le_of_lt (Nat.le_trans hcard hlen) hlt

def filter_step {α : Type} (p : α → Prop) (ll : llist α) (start : Nat) : Option (Nat × α) :=
  (OLEAST (fun i => start ≤ i ∧ ∃ x, LNTH i ll = some x ∧ p x)).bind
    (fun i => (LNTH i ll).map fun x => (i+1,x))

theorem filter_step_spec {α : Type} (p : α → Prop) (ll : llist α) (start next : Nat) (x : α)
    (h : filter_step p ll start = some (next,x)) :
    ∃ i, start ≤ i ∧ LNTH i ll = some x ∧ p x ∧ next = i+1 := by
  unfold filter_step at h
  cases ho : OLEAST (fun i => start ≤ i ∧ ∃ x, LNTH i ll = some x ∧ p x) with
  | none => simp [ho] at h
  | some i =>
    have hex : ∃ i, start ≤ i ∧ ∃ x, LNTH i ll = some x ∧ p x := by
      apply Classical.byContradiction
      intro hn
      simp [OLEAST,hn] at ho
    have hei : LEAST (fun i => start ≤ i ∧ ∃ x, LNTH i ll = some x ∧ p x) = i := by
      simpa only [OLEAST,if_pos hex,Option.some.injEq] using ho
    have hs := (_root_.Aux.LEAST_spec _ hex).1
    rw [hei] at hs
    obtain ⟨hle,y,hy,hp⟩ := hs
    have he : (i+1,y) = (next,x) := Option.some.inj (by simpa [ho,hy] using h)
    cases he
    exact ⟨i,hle,hy,hp,rfl⟩

theorem filter_contains {α : Type} (p : α → Prop) (ll : llist α) (k start : Nat) (e : α)
    (hle : start ≤ k) (hk : LNTH k ll = some e) (hp : p e) :
    ∃ n, LNTH n (LUNFOLD (filter_step p ll) start) = some e := by
  generalize hd : k-start = d
  induction d using Nat.strongRecOn generalizing start with
  | ind d ih =>
    let P := fun i => start ≤ i ∧ ∃ x, LNTH i ll = some x ∧ p x
    have hex : ∃ i, P i := ⟨k,hle,e,hk,hp⟩
    let i := LEAST P
    obtain ⟨hi,hmin⟩ := _root_.Aux.LEAST_spec P hex
    have hik : i ≤ k := by
      apply Classical.byContradiction
      intro hn
      exact hmin k (by omega) ⟨hle,e,hk,hp⟩
    obtain ⟨hstart,x,hx,hpx⟩ := hi
    have hs : filter_step p ll start = some (i+1,x) := by
      change (OLEAST P).bind (fun i => (LNTH i ll).map fun x => (i+1,x)) = _
      rw [OLEAST,if_pos hex]
      simp [hx,i]
    rw [unfoldStep,hs]
    by_cases he : i = k
    · have hke : LNTH i ll = some e := by rw [he]; exact hk
      have hxe : x = e := Option.some.inj (hx.symm.trans hke)
      subst x
      exact ⟨0,nthHead _ _⟩
    · obtain ⟨n,hn⟩ := ih (k-(i+1)) (by omega) (i+1) (by omega) rfl
      exact ⟨n+1,(nthCons _ _ n).trans hn⟩

theorem length_rel_finite' {α : Type} (ll : llist α) (n : Nat) (h : llength_rel ll n) : LFINITE ll := by
  induction h with
  | nil => exact .nil
  | cons a n t _ ih => exact .cons a t ih

theorem length_rel_unique {α : Type} [Nonempty α] (ll : llist α) (n m : Nat)
    (hn : llength_rel ll n) (hm : llength_rel ll m) : n = m := by
  have bound {ll : llist α} {n : Nat} (h : llength_rel ll n) : LNTH n ll = none := by
    induction h with
    | nil => exact nilRep 0
    | cons a n t _ ih => exact (nthCons a t n).trans ih
  by_cases hnm : n < m
  · obtain ⟨xs,hxs,_⟩ := take_length_rel hm m (Nat.le_refl _)
    have hh := take_nth m ll xs hxs n hnm
    rw [bound hn] at hh
    contradiction
  · by_cases hmn : m < n
    · obtain ⟨xs,hxs,_⟩ := take_length_rel hn n (Nat.le_refl _)
      have hh := take_nth n ll xs hxs m hmn
      rw [bound hm] at hh
      contradiction
    · omega

theorem length_rel_value {α : Type} [Nonempty α] (ll : llist α) (n : Nat) (h : llength_rel ll n) :
    LLENGTH ll = some n := by
  have hf := length_rel_finite' ll n h
  have he := Classical.epsilon_spec (length_rel_finite ll hf)
  exact (show LLENGTH ll = some (Classical.epsilon (fun n => llength_rel ll n)) from
    by simp [LLENGTH,hf]).trans (congrArg some (length_rel_unique _ _ _ he h))

theorem length_rel_nth {α : Type} (ll : llist α) (n : Nat) (h : llength_rel ll n)
    (i : Nat) (x : α) (hi : LNTH i ll = some x) : i < n := by
  induction h generalizing i with
  | nil => rw [nthRep,nilRep] at hi; contradiction
  | cons a n t _ ih =>
    cases i with
    | zero => omega
    | succ i => have hh := ih i ((nthCons _ _ _).symm.trans hi); omega

theorem filter_length {α : Type} (p : α → Prop) (ll : llist α) (N : Nat)
    (hl : llength_rel ll N) (start : Nat) :
    ∃ n, n ≤ N-start ∧ llength_rel (LUNFOLD (filter_step p ll) start) n := by
  generalize hd : N-start = d
  induction d using Nat.strongRecOn generalizing start with
  | ind d ih =>
    rw [unfoldStep]
    cases hs : filter_step p ll start with
    | none => exact ⟨0,by omega,.nil⟩
    | some z =>
      obtain ⟨next,x⟩ := z
      obtain ⟨i,hstart,hi,_,rfl⟩ := filter_step_spec p ll start next x hs
      have hlt := length_rel_nth ll N hl i x hi
      obtain ⟨n,hn,hr⟩ := ih (N-(i+1)) (by omega) (i+1) rfl
      exact ⟨n+1,by omega,.cons x n _ hr⟩

theorem inverse_on_vars :
    ∀ s vars x, ((∀ x, MEM x vars → ∃ y, TYPE_SUBST s (Tyvar x) = Tyvar y) ∧ ∀ x y, MEM x vars ∧ MEM y vars ∧
        TYPE_SUBST s (Tyvar x) = TYPE_SUBST s (Tyvar y) → x = y) ∧ MEM x vars →
    TYPE_SUBST (MAP (fun x => (Tyvar x, TYPE_SUBST (clean_tysubst s) (Tyvar x))) (nub vars))
        (TYPE_SUBST s (Tyvar x)) = Tyvar x := by
  rintro s vars x ⟨⟨hv, hi⟩, hx⟩
  obtain ⟨y, hy⟩ := hv x hx
  rw [hy, TYPE_SUBST]
  have aux : ∀ xs : List mlstring, (∀ a ∈ xs, a ∈ vars) → x ∈ xs →
      holSyntaxLib.REV_ASSOCD (Tyvar y)
        (xs.map (fun a => (Tyvar a, TYPE_SUBST (clean_tysubst s) (Tyvar a)))) (Tyvar y) = Tyvar x := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro hs hm
      by_cases he : TYPE_SUBST (clean_tysubst s) (Tyvar a) = Tyvar y
      · have hax : a = x := hi a x ⟨hs a (by simp), hx,
          (clean_tysubst_TYPE_SUBST_eq (Tyvar a) s).trans (he.trans hy.symm)⟩
        simp only [List.map_cons, holSyntaxLib.REV_ASSOCD, he, if_true]
        exact congrArg Tyvar hax
      · have hxa : x ≠ a := by
          intro h
          subst a
          exact he ((clean_tysubst_TYPE_SUBST_eq (Tyvar x) s).symm.trans hy)
        simpa [holSyntaxLib.REV_ASSOCD, he] using
          ih (fun b hb => hs b (by simp [hb])) ((List.mem_cons.mp hm).resolve_left hxa)
  exact aux (nub vars) (fun a ha => (_root_.Aux.M15PartA.nub_mem vars a).mp ha)
    ((_root_.Aux.M15PartA.nub_mem vars x).mpr hx)

end Aux.M15PartA
namespace holSyntaxCyclicity
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar

/- HOL4: Definition equal_ts_on_def:
  equal_ts_on s s' vars =
    !x. MEM x vars ==> TYPE_SUBST s (Tyvar x) = TYPE_SUBST s' (Tyvar x) -/
def equal_ts_on (s t : Subst) (vs : List mlstring) :=
  ∀ x ∈ vs, TYPE_SUBST s (Tyvar x) = TYPE_SUBST t (Tyvar x)

/- HOL4: Definition equiv_ts_on_def:
  equiv_ts_on s s' vars =
  ?η. var_renaming η /\ equal_ts_on s (MAP (TYPE_SUBST η ## I) s' ++ η) vars -/
def equiv_ts_on (s t : Subst) (vs : List mlstring) :=
  ∃ η, var_renaming η ∧ equal_ts_on s (t.map (Prod.map (TYPE_SUBST η) id) ++ η) vs

/- HOL4: Definition equiv_def:
  equiv x y = ?s. var_renaming s /\ x = LR_TYPE_SUBST s y -/
def equiv (x y : Node) := ∃ s, var_renaming s ∧ x = LR_TYPE_SUBST s y

/- HOL4: Definition wf_pqs_def:
  wf_pqs = EVERY (UNCURRY $/\ o (is_const_or_type ## is_const_or_type)) -/
def wf_pqs (ps : List (Node × Node)) :=
  EVERY (fun p => is_const_or_type p.1 ∧ is_const_or_type p.2) ps

/- HOL4: Definition sol_seq_def:
  sol_seq rs pqs =
    (wf_pqs pqs
    /\ (LENGTH rs = LENGTH pqs
    /\ !i. SUC i < LENGTH rs ==>
    LR_TYPE_SUBST (EL i rs) (SND (EL i pqs))
    = LR_TYPE_SUBST (EL (SUC i) rs) (FST (EL (SUC i) pqs)))) -/
def sol_seq (rs : List Subst) (ps : List (Node × Node)) :=
  wf_pqs ps ∧ rs.length = ps.length ∧ ∀ i, i+1 < rs.length →
    LR_TYPE_SUBST (EL i rs) (EL i ps).2 = LR_TYPE_SUBST (EL (i+1) rs) (EL (i+1) ps).1

/- HOL4: Definition mg_sol_seq_def:
  mg_sol_seq rs pqs =
    (sol_seq rs pqs
    /\ !rs'. sol_seq rs' pqs ==>
    ?es. LENGTH es = LENGTH rs /\
    !i. i < LENGTH rs ==>
    equal_ts_on (MAP (TYPE_SUBST (EL i es) ## I) (EL i rs) ++ (EL i es)) (EL i rs') (FV (FST (EL i pqs)))) -/
def mg_sol_seq (rs : List Subst) (ps : List (Node × Node)) :=
  sol_seq rs ps ∧ ∀ ts, sol_seq ts ps → ∃ es : List Subst, es.length = rs.length ∧
    ∀ i, i < rs.length → equal_ts_on
      ((EL i rs).map (Prod.map (TYPE_SUBST (EL i es)) id) ++ EL i es)
      (EL i ts) (FV (EL i ps).1)

/- HOL4: Definition invertible_on_def[nocompute]:
  invertible_on s vars =
  ?s'. !x. MEM x vars ==> TYPE_SUBST s' (TYPE_SUBST s (Tyvar x)) = Tyvar x -/
def invertible_on (s : Subst) (vs : List mlstring) :=
  ∃ t, ∀ x ∈ vs, TYPE_SUBST t (TYPE_SUBST s (Tyvar x)) = Tyvar x

/- HOL4: Definition inverse_on_def:
  inverse_on s vars = FILTER ((λx. MEM x $ MAP Tyvar vars) o SND) $ clean_tysubst s -/
def inverse_on (s : Subst) (vs : List mlstring) :=
  FILTER (fun p => p.2 ∈ vs.map Tyvar) (clean_tysubst s)

/- HOL4: Definition path_starting_at_def:
  path_starting_at dep k rs pqs =
  (
    wf_pqs pqs
    /\ k < LENGTH rs
    /\ LENGTH rs = LENGTH pqs
    /\ EVERY (UNCURRY dep) (DROP k pqs)
    /\ equiv_ts_on [] (EL k rs) (FV (FST (EL k pqs)))
    /\ sol_seq (DROP k rs) (DROP k pqs)
  ) -/
def path_starting_at (dep : Node → Node → Prop) (k : Nat) (rs : List Subst) (ps : List (Node × Node)) :=
  wf_pqs ps ∧ k < rs.length ∧ rs.length = ps.length ∧ EVERY (Function.uncurry dep) (ps.drop k) ∧
  equiv_ts_on [] (EL k rs) (FV (EL k ps).1) ∧ sol_seq (rs.drop k) (ps.drop k)

/- HOL4: Definition is_instance_LR_def:
  (is_instance_LR (INR c1) (INR c2) =
    ?m ty1 ty2. c1 = Const m ty1 /\ c2 = Const m ty2 /\ is_instance ty1 ty2)
  /\ (is_instance_LR (INL ty1) (INL ty2) = is_instance ty1 ty2)
  /\ (is_instance_LR _ _ = F) -/
def is_instance_LR : Node → Node → Prop
  | .inr a, .inr b => ∃ m t u, a = Const m t ∧ b = Const m u ∧ is_instance t u
  | .inl t, .inl u => is_instance t u
  | _, _ => False

/- HOL4: Definition instance_LR_compute_def:
  (instance_LR_compute ((INR c1):type+term) (INR c2) =
    case (c1,c2) of
      | (Const m ty1,Const n ty2) => if (m = n)
        then instance_subst [(ty2,ty1)] [] [] else NONE
      | (_,_) => NONE)
  /\ (instance_LR_compute (INL ty1) (INL ty2) = instance_subst [(ty2,ty1)] [] [])
  /\ (instance_LR_compute _ _ = NONE) -/
def instance_LR_compute : Node → Node → Option (Subst × List mlstring)
  | .inr (Const m t), .inr (Const n u) => if m = n then instance_subst [(u,t)] [] [] else none
  | .inl t, .inl u => instance_subst [(u,t)] [] []
  | _, _ => none

/- HOL4: Definition is_instance_LR_compute_def:
  is_instance_LR_compute x y = IS_SOME (instance_LR_compute x y) -/
def is_instance_LR_compute (x y : Node) := IS_SOME (instance_LR_compute x y)

/- HOL4: Definition instance_subst_LR_def:
  (instance_subst_LR (INR (Const m ty1)) (INR (Const m' ty2)) =
    if m = m' then OPTION_MAP FST (instance_subst [(ty2,ty1)] [] [])
    else NONE)
  /\ (instance_subst_LR (INL ty1) (INL ty2) =
    OPTION_MAP FST (instance_subst [(ty2,ty1)] [] []))
  /\ (instance_subst_LR _ _ = NONE) -/
def instance_subst_LR (x y : Node) := OPTION_MAP Prod.fst (instance_LR_compute x y)

/- HOL4: Definition orth_LR_def:
  (orth_LR (INL p) (INL q) = orth_ty p q)
  /\ (orth_LR (INR (Const c ty1)) (INR (Const d ty2)) = orth_ci (Const c ty1) (Const d ty2))
  /\ (orth_LR (INL _) (INR $ Const _ _) = T)
  /\ (orth_LR (INR $ Const _ _) (INL _) = T)
  /\ (orth_LR _ _ = F) -/
def orth_LR : Node → Node → Prop
  | .inl p, .inl q => orth_ty p q
  | .inr (Const m t), .inr (Const n u) => orth_ci (Const m t) (Const n u)
  | .inl _, .inr (Const _ _) | .inr (Const _ _), .inl _ => True
  | _, _ => False

/- HOL4: Definition cyclic_dep_def:
  cyclic_dep dep =
  (?pqs rs.
    path_starting_at dep 0 rs pqs
    /\ is_instance_LR (FST (EL 0 pqs)) (LR_TYPE_SUBST (EL (PRE $ LENGTH rs) rs) (SND (EL (PRE $ LENGTH pqs) pqs)))) -/
def cyclic_dep (dep : Node → Node → Prop) :=
  ∃ ps rs, path_starting_at dep 0 rs ps ∧
    is_instance_LR (EL 0 ps).1 (LR_TYPE_SUBST (EL (rs.length-1) rs) (EL (ps.length-1) ps).2)

/- HOL4: Definition composable_dep_def:
  composable_dep dep =
  !pqs rs p q. dep p q /\ path_starting_at dep 0 rs pqs
  ==>
    is_instance_LR p (LR_TYPE_SUBST (LAST rs) (SND (LAST pqs)))
    \/
    is_instance_LR (LR_TYPE_SUBST (LAST rs) (SND (LAST pqs))) p
    \/
    orth_LR (LR_TYPE_SUBST (LAST rs) (SND (LAST pqs))) p -/
def composable_dep (dep : Node → Node → Prop) :=
  ∀ ps rs p q, dep p q ∧ path_starting_at dep 0 rs ps →
    let t := LR_TYPE_SUBST (LAST rs) (LAST ps).2
    is_instance_LR p t ∨ is_instance_LR t p ∨ orth_LR t p

/- HOL4: Definition type_size_LR_def:
  (type_size_LR (INL t) = type_size' t)
  /\ (type_size_LR (INR (Const m t)) = type_size' t) -/
def type_size_LR : Node → Nat
  | .inl t | .inr (Const _ t) => type_size' t
  | _ => ARB

/- HOL4: Definition sol_seq_measure_def:
  sol_seq_measure q p =
    (type_size_LR q <= type_size_LR p /\
    (LENGTH (FV p) < LENGTH (FV q) \/ type_size_LR q < type_size_LR p)) -/
def sol_seq_measure (q p : Node) :=
  type_size_LR q ≤ type_size_LR p ∧
    ((FV p).length < (FV q).length ∨ type_size_LR q < type_size_LR p)

/- HOL4: Definition has_mg_sol_leq_def:
  has_mg_sol_leq pqs p =
  ?rs. mg_sol_seq rs pqs
    /\ is_const_or_type p
    /\ 0 < LENGTH rs
    /\ is_instance_LR p (LR_TYPE_SUBST (LAST rs) (SND (LAST pqs))) -/
def has_mg_sol_leq (ps : List (Node × Node)) (p : Node) :=
  ∃ rs, mg_sol_seq rs ps ∧ is_const_or_type p ∧ 0 < rs.length ∧
    is_instance_LR p (LR_TYPE_SUBST (LAST rs) (LAST ps).2)

/- HOL4: Definition has_mg_sol_geq_def:
  has_mg_sol_geq pqs p =
  ?rs. mg_sol_seq rs pqs
    /\ is_const_or_type p
    /\ 0 < LENGTH rs
    /\ is_instance_LR (LR_TYPE_SUBST (LAST rs) (SND (LAST pqs))) p -/
def has_mg_sol_geq (ps : List (Node × Node)) (p : Node) :=
  ∃ rs, mg_sol_seq rs ps ∧ is_const_or_type p ∧ 0 < rs.length ∧
    is_instance_LR (LR_TYPE_SUBST (LAST rs) (LAST ps).2) p

/- HOL4: Definition seq_asc_def:
  seq_asc pqs =
  (wf_pqs pqs /\ !i.
  0 < i /\ i < LENGTH pqs ==>
  has_mg_sol_leq (TAKE i pqs) (FST (EL i pqs))) -/
def seq_asc (ps : List (Node × Node)) :=
  wf_pqs ps ∧ ∀ i, 0 < i ∧ i < ps.length → has_mg_sol_leq (ps.take i) (EL i ps).1

/- HOL4: Definition infin_or_leq_def:
  infin_or_leq ll k P =
    (~LFINITE ll \/ (LFINITE ll /\ k <= THE (LLENGTH ll) /\ P)) -/
def infin_or_leq {α : Type} (ll : llist α) (k : Nat) (P : Prop) :=
  ¬ LFINITE ll ∨ (LFINITE ll ∧ k ≤ THE (LLENGTH ll) ∧ P)

/- HOL4: Definition wf_pqs_inf_def:
  wf_pqs_inf (pqs:((type + term) # (type + term)) llist) =
  every (λx. is_const_or_type (FST x) /\ is_const_or_type (SND x)) pqs -/
def wf_pqs_inf (ps : llist (Node × Node)) :=
  HOL.llist.every (fun p => is_const_or_type p.1 ∧ is_const_or_type p.2) ps

/- HOL4: Definition seq_k_asc_inf_def:
  seq_k_asc_inf k pqs =
  (wf_pqs_inf pqs /\ ~LFINITE pqs /\
  !i. k < i ==> has_mg_sol_leq (THE (LTAKE i pqs)) (FST (THE (LNTH i pqs)))) -/
def seq_k_asc_inf (k : Nat) (ps : llist (Node × Node)) :=
  wf_pqs_inf ps ∧ ¬ LFINITE ps ∧
    ∀ i, k < i → has_mg_sol_leq (THE (LTAKE i ps)) (THE (LNTH i ps)).1

/- HOL4: Definition seq_asc_inf_def:
  seq_asc_inf pqs = seq_k_asc_inf 0 pqs -/
def seq_asc_inf := seq_k_asc_inf 0

/- HOL4: Definition sol_seq_inf_def:
  sol_seq_inf rs pqs =
    ((!i. LR_TYPE_SUBST (THE (LNTH i rs)) (SND (THE (LNTH i pqs)))
    = LR_TYPE_SUBST (THE (LNTH (SUC i) rs)) (FST (THE (LNTH (SUC i) pqs))))
    /\ ~LFINITE rs /\ ~LFINITE pqs
    /\ wf_pqs_inf pqs) -/
def sol_seq_inf (rs : llist Subst) (ps : llist (Node × Node)) :=
  (∀ i, LR_TYPE_SUBST (THE (LNTH i rs)) (THE (LNTH i ps)).2 =
        LR_TYPE_SUBST (THE (LNTH (i+1) rs)) (THE (LNTH (i+1) ps)).1) ∧
  ¬ LFINITE rs ∧ ¬ LFINITE ps ∧ wf_pqs_inf ps

/- HOL4: Definition wf_dep_def:
  wf_dep dep  = !x y. dep x y ==> is_const_or_type x /\ is_const_or_type y -/
def wf_dep (dep : Node → Node → Prop) :=
  ∀ x y, dep x y → is_const_or_type x ∧ is_const_or_type y

/- HOL4: Definition monotone_compute_def:
  monotone_compute dep = EVERY (λ(p,q). list_subset (FV (q)) (FV (p))) dep -/
def monotone_compute (ps : List (Node × Node)) := EVERY (fun p => list_subset (FV p.2) (FV p.1)) ps

/- HOL4: Definition unify_LR_def:
  (unify_LR (INL ty) (INL ty') = unify ty ty')
  /\ (unify_LR (INR $ Const c ty) (INR $ Const d ty')
    = if c = d then unify ty ty' else NONE)
  /\ (unify_LR _ _ = NONE) -/
def unify_LR : Node → Node → Option (Subst × Subst)
  | .inl t, .inl u => unify t u
  | .inr (Const c t), .inr (Const d u) => if c = d then unify t u else none
  | _, _ => none

/- HOL4: Definition has_path_to_def:
  has_path_to dep k x y =
    ?rs pqs. path_starting_at dep 0 rs pqs /\ k = LENGTH pqs
      /\ equal_ts_on [] (HD rs) (FV $ FST $ HD pqs)
      /\ x = FST $ HD pqs
      /\ equiv y (LR_TYPE_SUBST (LAST rs) (SND $ LAST pqs)) -/
def has_path_to (dep : Node → Node → Prop) (k : Nat) (x y : Node) :=
  ∃ rs ps, path_starting_at dep 0 rs ps ∧ k = ps.length ∧
    equal_ts_on [] (HD rs) (FV (HD ps).1) ∧ x = (HD ps).1 ∧
    equiv y (LR_TYPE_SUBST (LAST rs) (LAST ps).2)

/- HOL4: Definition cyclic_len_def:
  cyclic_len dep k = ?x y. has_path_to dep k x y /\ is_instance_LR x y -/
def cyclic_len (dep : Node → Node → Prop) (k : Nat) :=
  ∃ x y, has_path_to dep k x y ∧ is_instance_LR x y

/- HOL4: Definition composable_def:
  composable q p =
    !s_q s_p. unify_LR q p = SOME (s_q, s_p)
    ==> (invertible_on s_q (FV q) \/ invertible_on s_p (FV p)) -/
def composable (q p : Node) :=
  ∀ a b, unify_LR q p = some (a,b) → invertible_on a (FV q) ∨ invertible_on b (FV p)

/- HOL4: Datatype:
  composability_result = Continue ((type#type) list) | Ignore | Uncomposable -/
inductive composability_result where
  | Continue : Subst → composability_result
  | Ignore
  | Uncomposable
  deriving Inhabited
export composability_result (Continue Ignore Uncomposable)

/- HOL4: ⊢ (∀a0 f v v0. composability_result_CASE (Continue a0) f v v0 = f a0) ∧
  (∀f v v0. composability_result_CASE Ignore f v v0 = v) ∧ ∀f v v0. composability_result_CASE Uncomposable f v v0 = v0 -/
def composability_result_CASE (x : composability_result) (f : Subst → α) (a b : α) :=
  match x with
  | Continue s => f s
  | Ignore => a
  | Uncomposable => b

/- HOL4: ⊢ (∀a0. composability_result_size (Continue a0) = 1 + list_size (pair_size type_size type_size) a0) ∧
  composability_result_size Ignore = 0 ∧ composability_result_size Uncomposable = 0 -/
def composability_result_size : composability_result → Nat
  | Continue s => 1 + list_size (pair_size type_size type_size) s
  | _ => 0

/- HOL4: ⊢ (∀a. composability_result_ABS (composability_result_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ composability_result_REP (composability_result_ABS r) = r -/
opaque composability_result_bij : HOL.Aux.DatatypeBijection ((Subst) ⊕ Unit ⊕ Unit) composability_result := {
  abs := fun
    | (Sum.inl x) => Continue x
    | (Sum.inr (Sum.inl _)) => Ignore
    | (Sum.inr (Sum.inr _)) => Uncomposable
  rep := fun
    | Continue x => (Sum.inl x)
    | Ignore => (Sum.inr (Sum.inl ()))
    | Uncomposable => (Sum.inr (Sum.inr ()))
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by
    intro x
    cases x with
      | inl => rfl
      | inr x => 
        cases x with
        | inl => rfl
        | inr x =>rfl
}

/- HOL4: ⊢ (∀a. composability_result_ABS (composability_result_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ composability_result_REP (composability_result_ABS r) = r -/
def composability_result_ABS := composability_result_bij.abs

/- HOL4: ⊢ (∀a. composability_result_ABS (composability_result_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ composability_result_REP (composability_result_ABS r) = r -/
def composability_result_REP := composability_result_bij.rep

/- HOL4: ⊢ composability_result_CONS = composability_result_ABS -/
def composability_result_CONS := composability_result_bij.abs

/- HOL4: Definition composable_one_def:
  composable_one q p =
    case unify_LR q p of
      | NONE => Ignore
      | SOME (s_q,s_p) =>
    let sp_inv = invertible_on s_p (FV p) ;
        sq_inv = invertible_on s_q (FV q)
    in
      if sp_inv /\ ~sq_inv
      (* p is a strict instance of q, witnessed by (s_p^-1) (s_q) q = p *)
      then Ignore
      else if ~sp_inv /\ ~sq_inv
      (* both are not invertible *)
      then Uncomposable
      else if ~sp_inv /\ sq_inv
      (* q is a strict instance of p, witnessed by q = (s_q^-1) (s_p) p *)
      then Continue s_p (*, inverse_on s_q (tyvars q)) *)
      (* both are invertible, thus q = p modulo type variable renaming *)
      else Continue [] -/
def composable_one (q p : Node) :=
  match unify_LR q p with
  | none => Ignore
  | some (a,b) =>
    let i := invertible_on b (FV p)
    let j := invertible_on a (FV q)
    if i ∧ ¬j then Ignore
    else if ¬i ∧ ¬j then Uncomposable
    else if ¬i ∧ j then Continue b
    else Continue []

/- HOL4: Definition composable_step_def:
  (composable_step _ [] step = INL step)
  /\ (composable_step q (p::dep) step =
    case composable_one q (FST p) of
       | Ignore => composable_step q dep step
       | Continue ρ =>
          composable_step q dep (LR_TYPE_SUBST ρ (SND p) :: step)
       | Uncomposable => INR p (* returns a counter-example *)
  ) -/
def composable_step (q : Node) : List (Node × Node) → List Node → Sum (List Node) (Node × Node)
  | [], step => .inl step
  | p::dep, step =>
    match composable_one q p.1 with
    | Ignore => composable_step q dep step
    | Continue s => composable_step q dep (LR_TYPE_SUBST s p.2 :: step)
    | Uncomposable => .inr p

/- HOL4: Definition composable_step_inv_def:
  composable_step_inv q dep dep' steps = (
    is_const_or_type q /\ wf_pqs dep
    /\ ?done. dep = done ++ dep'
    /\ (!x. MEM x steps <=>
      ?p s_q s_p. MEM p done /\ unify_LR q $ FST p = SOME (s_q, s_p)
        /\ invertible_on s_q (FV q)
        /\ (~invertible_on s_p (FV $ FST p) ==> x = LR_TYPE_SUBST s_p $ SND p)
        /\ (invertible_on s_p (FV $ FST p) ==> x = SND p)
      )
    /\ EVERY (λp. composable q (FST p)) done
  ) -/
def composable_step_inv (q : Node) (dep rest : List (Node × Node)) (steps : List Node) :=
  is_const_or_type q ∧ wf_pqs dep ∧ ∃ init, dep = init ++ rest ∧
    (∀ x, x ∈ steps ↔ ∃ p a b, p ∈ init ∧ unify_LR q p.1 = some (a,b) ∧
      invertible_on a (FV q) ∧
      (¬ invertible_on b (FV p.1) → x = LR_TYPE_SUBST b p.2) ∧
      (invertible_on b (FV p.1) → x = p.2)) ∧
    EVERY (fun p => composable q p.1) init

/- HOL4: Definition composable_step_inv_INR_def:
  composable_step_inv_INR q p dep =
    ?pre suff. dep = pre ++ [p] ++ suff
    /\ ~(composable q $ FST p)
    /\ EVERY (λp. composable q $ FST p) pre -/
def composable_step_inv_INR {α : Type} (q : Node) (p : Node × α) (dep : List (Node × α)) :=
  ∃ pre suff, dep = pre ++ [p] ++ suff ∧ ¬ composable q p.1 ∧
    EVERY (fun x => composable q x.1) pre

/- HOL4: Definition composable_len_def:
  composable_len dep n =
    !x y p. has_path_to dep n x y
      /\ UNCURRY dep p ==> composable y (FST p) -/
def composable_len (dep : Node → Node → Prop) (n : Nat) :=
  ∀ x y (p : Node × Node), has_path_to dep n x y ∧ dep p.1 p.2 → composable y p.1

/- HOL4: Datatype: ext_step =
    Non_comp_step ((type+term) # (type+term) # (type+term) # (type+term))
    | Cyclic_step ((type+term) # (type+term) # (type+term))
    | Maybe_cyclic | Acyclic num -/
inductive ext_step where
  | Non_comp_step : Node × Node × Node × Node → ext_step
  | Cyclic_step : Node × Node × Node → ext_step
  | Maybe_cyclic
  | Acyclic : Nat → ext_step
  deriving Inhabited
export ext_step (Non_comp_step Cyclic_step Maybe_cyclic Acyclic)

/- HOL4: ⊢ (∀a0 f f0 v f1. ext_step_CASE (Non_comp_step a0) f f0 v f1 = f a0) ∧
  (∀a0 f f0 v f1. ext_step_CASE (Cyclic_step a0) f f0 v f1 = f0 a0) ∧
  (∀f f0 v f1. ext_step_CASE Maybe_cyclic f f0 v f1 = v) ∧ ∀a0 f f0 v f1. ext_step_CASE (Acyclic a0) f f0 v f1 = f1 a0 -/
def ext_step_CASE (x : ext_step) (f : Node × Node × Node × Node → α)
    (g : Node × Node × Node → α) (a : α) (h : Nat → α) :=
  match x with
  | Non_comp_step p => f p
  | Cyclic_step p => g p
  | Maybe_cyclic => a
  | Acyclic n => h n

/- HOL4: ⊢ (∀a0.
     ext_step_size (Non_comp_step a0) =
     1 +
     pair_size (full_sum_size type_size term_size)
       (pair_size (full_sum_size type_size term_size)
          (pair_size (full_sum_size type_size term_size) (full_sum_size type_size term_size))) a0) ∧
  (∀a0.
     ext_step_size (Cyclic_step a0) =
     1 +
     pair_size (full_sum_size type_size term_size)
       (pair_size (full_sum_size type_size term_size) (full_sum_size type_size term_size)) a0) ∧
  ext_step_size Maybe_cyclic = 0 ∧ ∀a0. ext_step_size (Acyclic a0) = 1 + a0 -/
def ext_step_size (x : ext_step) :=
  let s := full_sum_size type_size term_size
  match x with
  | Non_comp_step p => 1 + pair_size s (pair_size s (pair_size s s)) p
  | Cyclic_step p => 1 + pair_size s (pair_size s s) p
  | Maybe_cyclic => 0
  | Acyclic n => 1 + n

/- HOL4: ⊢ (∀a. ext_step_ABS (ext_step_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ext_step_REP (ext_step_ABS r) = r -/
opaque ext_step_bij : HOL.Aux.DatatypeBijection ((Node × Node × Node × Node) ⊕ (Node × Node × Node) ⊕ Unit ⊕ (Nat)) ext_step := {
  abs := fun
    | (Sum.inl x) => Non_comp_step x
    | (Sum.inr (Sum.inl x)) => Cyclic_step x
    | (Sum.inr (Sum.inr (Sum.inl _))) => Maybe_cyclic
    | (Sum.inr (Sum.inr (Sum.inr x))) => Acyclic x
  rep := fun
    | Non_comp_step x => (Sum.inl x)
    | Cyclic_step x => (Sum.inr (Sum.inl x))
    | Maybe_cyclic => (Sum.inr (Sum.inr (Sum.inl ())))
    | Acyclic x => (Sum.inr (Sum.inr (Sum.inr x)))
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by
    intro x
    cases x with
      | inl => rfl
      | inr x => 
        cases x with
        | inl => rfl
        | inr x => 
          cases x with
          | inl => rfl
          | inr x =>rfl
}

/- HOL4: ⊢ (∀a. ext_step_ABS (ext_step_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ext_step_REP (ext_step_ABS r) = r -/
def ext_step_ABS := ext_step_bij.abs

/- HOL4: ⊢ (∀a. ext_step_ABS (ext_step_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ext_step_REP (ext_step_ABS r) = r -/
def ext_step_REP := ext_step_bij.rep

/- HOL4: ⊢ ext_step_CONS = ext_step_ABS -/
def ext_step_CONS := ext_step_bij.abs

/- HOL4: Definition dep_step_def:
  (dep_step dep [] res = INL res)
  /\ (dep_step dep ((p,q)::ext) extd =
      case composable_step q dep [] of
      | INR q' => INR $ Non_comp_step (p,q,q') (* not composable *)
      | INL extd' =>
          let
            extd'' = MAP (λx. (p, x)) extd' ;
            has_cycles = FILTER (UNCURRY is_instance_LR_compute) extd''
          in case NULL has_cycles of
          | F => INR $ Cyclic_step (p,q,SND $ HD has_cycles) (* cycle found *)
          | T => dep_step dep ext (extd ++ extd'')) -/
def dep_step (dep : List (Node × Node)) :
    List (Node × Node) → List (Node × Node) → Sum (List (Node × Node)) ext_step
  | [], res => .inl res
  | (p,q)::ext, acc =>
    match composable_step q dep [] with
    | .inr r => .inr (Non_comp_step (p,q,r))
    | .inl xs =>
      let ys := xs.map (fun x => (p,x))
      let cycles := FILTER (Function.uncurry is_instance_LR_compute) ys
      if cycles = [] then dep_step dep ext (acc ++ ys)
      else .inr (Cyclic_step (p,q,(HD cycles).2))

/- HOL4: Definition dep_step_inv_def:
  dep_step_inv dep dep' rest dep'dep = (
    wf_pqs dep'dep
    /\ wf_pqs (dep ++ dep' ++ rest)
    /\ (!q. MEM q dep' ==>
        ?extd. composable_step (SND q) dep [] = INL extd /\
        EVERY ($~ o UNCURRY is_instance_LR) (MAP (λx. (FST q,x)) extd))
    /\ ?init. dep' = init ++ rest /\
      !x. MEM x dep'dep <=>
        ?q res. MEM q init /\ FST q = FST x
        /\ composable_step (SND q) dep [] = INL res /\ MEM (SND x) res
        /\ EVERY ($~ o UNCURRY is_instance_LR) $ MAP (λx. FST q, x) res) -/
def dep_step_inv (dep dep' rest acc : List (Node × Node)) :=
  wf_pqs acc ∧ wf_pqs (dep ++ dep' ++ rest) ∧
  (∀ q ∈ dep', ∃ xs, composable_step q.2 dep [] = .inl xs ∧
    EVERY (fun p => ¬ is_instance_LR p.1 p.2) (xs.map (fun x => (q.1,x)))) ∧
  ∃ init, dep' = init ++ rest ∧
    ∀ x, x ∈ acc ↔ ∃ q res, q ∈ init ∧ q.1 = x.1 ∧
      composable_step q.2 dep [] = .inl res ∧ x.2 ∈ res ∧
      EVERY (fun p => ¬ is_instance_LR p.1 p.2) (res.map (fun y => (q.1,y)))

/- HOL4: Definition dep_steps_def:
     (dep_steps dep k [] = Acyclic k) (* longest dep chain *)
  /\ (dep_steps dep 0 _  = Maybe_cyclic) (* reached given depth *)
  /\ (dep_steps dep (SUC k) dep' =
    case dep_step dep dep' [] of
       | INL dep' => dep_steps dep k dep'
       | INR x => x
  ) -/
def dep_steps (dep : List (Node × Node)) : Nat → List (Node × Node) → ext_step
  | k, [] => Acyclic k
  | 0, _::_ => Maybe_cyclic
  | k+1, x::xs =>
    match dep_step dep (x::xs) [] with
    | .inl ys => dep_steps dep k ys
    | .inr e => e

/- HOL4: Definition dep_steps_inv_def:
  dep_steps_inv dep k deps k' deps' <=>
    wf_pqs (dep ++ deps ++ deps')
    /\ k' <= k
    /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') (k - k') deps deps'
    /\ !deps''. 0 < k - k'
      /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') (PRE $ k - k') deps deps''
      ==> ~NULL deps'' -/
def dep_steps_inv (dep : List (Node × Node)) (k : Nat) (xs : List (Node × Node))
    (j : Nat) (ys : List (Node × Node)) :=
  let R := fun a b => dep_step dep a [] = .inl b
  wf_pqs (dep ++ xs ++ ys) ∧ j ≤ k ∧ NRC R (k-j) xs ys ∧
    ∀ zs, 0 < k-j ∧ NRC R (k-j-1) xs zs → zs ≠ []

/- HOL4: ∀P. (∃(n:num). P n) <=> ∃n. P n ∧ ∀m. m < n ⇒ ¬P m -/
theorem WOP_eq :
    ∀ (P : Nat → Prop), (∃ n, P n) ↔ ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  intro P
  constructor
  · rintro ⟨n, hn⟩
    have h : ∀ n, P n → ∃ k, P k ∧ ∀ m, m < k → ¬ P m := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hp
        by_cases he : ∃ m, m < n ∧ P m
        · obtain ⟨m, hm, hp⟩ := he
          exact ih m hm hp
        · exact ⟨n, hp, fun m hm hp => he ⟨m, hm, hp⟩⟩
    exact h n hn
  · rintro ⟨n, hn, _⟩
    exact ⟨n, hn⟩

/- HOL4: ⊢ ∀ls. ¬NULL ls ⇒ FRONT ls = TAKE (PRE (LENGTH ls)) ls -/
theorem FRONT_TAKE_PRE {α : Type} [Nonempty α] :
    ∀ (ls : List α), ¬ NULL ls → FRONT ls = TAKE (PRE (LENGTH ls)) ls := by
  intro ls
  induction ls with
  | nil => simp [NULL]
  | cons a xs ih =>
    cases xs with
    | nil => simp [FRONT, PRE]
    | cons b xs => intro _; simpa [FRONT, PRE] using ih (by simp [NULL])

/- HOL4: (!s f. ALL_DISTINCT (MAP FST s) ==> ALL_DISTINCT (MAP FST (FILTER f s)))
  /\ !s f. ALL_DISTINCT (MAP SND s) ==> ALL_DISTINCT (MAP SND (FILTER f s)) -/
theorem ALL_DISTINCT_MAP_PAIR_FILTER {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] :
    (∀ (s : List (α × β)) f, ALL_DISTINCT (MAP Prod.fst s) → ALL_DISTINCT (MAP Prod.fst (FILTER f s))) ∧
      ∀ (s : List (γ × δ)) f, ALL_DISTINCT (MAP Prod.snd s) → ALL_DISTINCT (MAP Prod.snd (FILTER f s)) := by
  exact ⟨fun s f => _root_.Aux.M15PartA.distinct_map_filter Prod.fst f s,
    fun s f => _root_.Aux.M15PartA.distinct_map_filter Prod.snd f s⟩

/- HOL4: FST o SWAP = SND /\ SND o SWAP = FST -/
theorem FST_SWAP_SND {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] :
    (Prod.fst ∘ (SWAP : α × β → β × α)) = Prod.snd ∧
    (Prod.snd ∘ (SWAP : γ × δ → δ × γ)) = Prod.fst := by
  exact ⟨rfl, rfl⟩

/- HOL4: ∀P f l. EVERY P (MAP f l) ⇔ EVERY ((λx. P x) o f) l -/
theorem EVERY_MAP_o {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (P : β → Prop) (f : α → β) l, EVERY P (MAP f l) ↔ EVERY ((fun x => P x) ∘ f) l := by
  intro P f l
  induction l <;> simp_all [EVERY, Function.comp_def]

/- HOL4: !f g s. EVERY (λ(x,y). f x /\ g y) s
    = (EVERY f (MAP FST s) /\ EVERY g (MAP SND s)) -/
theorem EVERY_MAP_PAIR {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (f : α → Prop) (g : β → Prop) (s : List (α × β)), EVERY (fun (x, y) => f x ∧ g y) s ↔
      EVERY f (MAP Prod.fst s) ∧ EVERY g (MAP Prod.snd s) := by
  intro f g s
  induction s <;> simp_all [EVERY, and_assoc, and_left_comm, and_comm]

/- HOL4: !l k. ~NULL (DROP k l) ==> LAST (DROP k l) = LAST l -/
theorem LAST_DROP {α : Type} [Nonempty α] :
    ∀ (l : List α) k, ¬ NULL (DROP k l) → LAST (DROP k l) = LAST l := by
  intro l
  induction l with
  | nil => simp [NULL]
  | cons a xs ih =>
    intro k h
    cases k with
    | zero => rfl
    | succ k =>
      cases xs with
      | nil => simp [NULL] at h
      | cons b xs => exact ih k h

/- HOL4: !ls k. NULL (DROP k (TAKE k ls)) -/
theorem DROP_TAKE_NIL {α : Type} [Nonempty α] :
    ∀ (ls : List α) k, NULL (DROP k (TAKE k ls)) := by
  intro ls k
  simp [List.drop_take, NULL]

/- HOL4: !pqs dep. set pqs SUBSET dep <=> EVERY dep pqs -/
theorem set_SUBSET_EVERY {α : Type} [Nonempty α] :
    ∀ (pqs : List α) (dep : HOL.set α), SUBSET (LIST_TO_SET pqs) dep ↔ EVERY dep pqs := by
  intro pqs dep
  exact (_root_.Aux.M15PartA.every_mem dep pqs).symm

/- HOL4: !x. is_const_or_type x ==> LR_TYPE_SUBST [] x = x -/
theorem LR_TYPE_SUBST_NIL :
    ∀ x, is_const_or_type x → LR_TYPE_SUBST [] x = x := by
  intro x h
  cases x with
  | inl t => simp [LR_TYPE_SUBST, SUM_MAP, TYPE_SUBST_NIL]
  | inr t => cases t <;> simp_all [is_const_or_type, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, TYPE_SUBST_NIL]

/- HOL4: !t s. is_const_or_type t ==> is_const_or_type (LR_TYPE_SUBST s t) -/
theorem LR_TYPE_SUBST_type_preserving :
    ∀ t s, is_const_or_type t → is_const_or_type (LR_TYPE_SUBST s t) := by
  intro t s h
  cases t with
  | inl t => trivial
  | inr t => cases t <;> simp_all [is_const_or_type, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT]

/- HOL4: !x y s. is_const_or_type x /\ is_const_or_type y /\ set (FV x) ⊆ set (FV y)
  ==> set (FV (LR_TYPE_SUBST s x)) ⊆ set (FV (LR_TYPE_SUBST s y)) -/
theorem FV_LR_TYPE_SUBST_mono :
    ∀ x y s, is_const_or_type x ∧ is_const_or_type y ∧ SUBSET (LIST_TO_SET (FV x)) (LIST_TO_SET (FV y)) →
      SUBSET (LIST_TO_SET (FV (LR_TYPE_SUBST s x))) (LIST_TO_SET (FV (LR_TYPE_SUBST s y))) := by
  intro x y s h
  cases x with
  | inl t =>
    cases y with
    | inl u => exact tyvars_TYPE_SUBST_mono t u s h.2.2
    | inr u => cases u <;> simp_all [is_const_or_type, FV, tvars, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, tyvars_TYPE_SUBST_mono]
  | inr t =>
    cases t <;> simp_all [is_const_or_type]
    cases y with
    | inl u =>
      simpa only [FV, tvars, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT] using tyvars_TYPE_SUBST_mono _ u s h.2
    | inr u => cases u <;> simp_all [is_const_or_type, FV, tvars, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, tyvars_TYPE_SUBST_mono]

/- HOL4: ⊢ ∀s ty. TYPE_SUBST s ty = TYPE_SUBST (FILTER ((λx. MEM x (MAP Tyvar (tyvars ty))) ∘ SND) (clean_tysubst s)) ty -/
theorem TYPE_SUBST_wlog_eq :
    ∀ s ty, TYPE_SUBST s ty =
        TYPE_SUBST (FILTER ((fun x => MEM x (MAP Tyvar (tyvars ty))) ∘ Prod.snd) (clean_tysubst s)) ty := by
  intro s ty
  exact (clean_tysubst_TYPE_SUBST_eq ty s).trans (TYPE_SUBST_FILTER_SND_tyvars2' ty _)

/- HOL4: !p s. is_const_or_type p
  ==> LR_TYPE_SUBST s p = LR_TYPE_SUBST (clean_tysubst s) p -/
theorem clean_tysubst_LR_TYPE_SUBST_eq :
    ∀ p s, is_const_or_type p → LR_TYPE_SUBST s p = LR_TYPE_SUBST (clean_tysubst s) p := by
  intro p s h
  cases p with
  | inl t => exact congrArg Sum.inl (clean_tysubst_TYPE_SUBST_eq t s)
  | inr t =>
    cases t <;> simp_all only [is_const_or_type]
    simp only [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT]
    exact congrArg (fun t => Sum.inr (Const _ t)) (clean_tysubst_TYPE_SUBST_eq _ s)

/- HOL4: !p s. is_const_or_type p
  ==> LR_TYPE_SUBST s p =
  LR_TYPE_SUBST (FILTER ((λx. MEM x (MAP Tyvar (FV p))) ∘ SND) (clean_tysubst s)) p -/
theorem LR_TYPE_SUBST_wlog_eq :
    ∀ p s, is_const_or_type p →
      LR_TYPE_SUBST s p =
        LR_TYPE_SUBST (FILTER ((fun x => MEM x (MAP Tyvar (FV p))) ∘ Prod.snd) (clean_tysubst s)) p := by
  intro p s h
  cases p with
  | inl t => exact congrArg Sum.inl (TYPE_SUBST_wlog_eq s t)
  | inr t =>
    cases t <;> simp_all only [is_const_or_type]
    simp only [FV, tvars, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT]
    exact congrArg (fun t => Sum.inr (Const _ t)) (TYPE_SUBST_wlog_eq s _)

/- HOL4: !p s. is_const_or_type p
  ==> ?s'. LR_TYPE_SUBST s p = LR_TYPE_SUBST s' p
    /\ ALL_DISTINCT (MAP SND s')
    /\ EVERY ((λx. MEM x (MAP Tyvar (FV p))) ∘ SND) s' -/
theorem LR_TYPE_SUBST_wlog_eq' :
    ∀ p s, is_const_or_type p →
      ∃ s', LR_TYPE_SUBST s p = LR_TYPE_SUBST s' p ∧ ALL_DISTINCT (MAP Prod.snd s') ∧
      EVERY ((fun x => MEM x (MAP Tyvar (FV p))) ∘ Prod.snd) s' := by
  intro p s hp
  refine ⟨_, LR_TYPE_SUBST_wlog_eq p s hp, ?_, ?_⟩
  · exact @ALL_DISTINCT_MAP_PAIR_FILTER Unit Unit type type inferInstance inferInstance inferInstance inferInstance |>.2 _ _ (clean_tysubst_ALL_DISTINCT_MAP_SND s)
  · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    intro x hx
    exact ((_root_.Aux.M15PartA.mem_filter _ _ _).mp hx).2

/- HOL4: !p s. is_const_or_type p
  ==> LR_TYPE_SUBST s p =
  LR_TYPE_SUBST (FILTER ((λx. MEM x (MAP Tyvar (FV p))) ∘ SND) s) p -/
theorem LR_TYPE_SUBST_wlog_eq'' :
    ∀ p s, is_const_or_type p →
      LR_TYPE_SUBST s p = LR_TYPE_SUBST (FILTER ((fun x => MEM x (MAP Tyvar (FV p))) ∘ Prod.snd) s) p := by
  intro p s h
  cases p with
  | inl t => exact congrArg Sum.inl (TYPE_SUBST_FILTER_SND_tyvars2' t s)
  | inr t =>
    cases t <;> simp_all only [is_const_or_type]
    simp only [FV, tvars, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT]
    exact congrArg (fun t => Sum.inr (Const _ t)) (TYPE_SUBST_FILTER_SND_tyvars2' _ s)

/- HOL4: MEM x (FV p) /\ TYPE_SUBST s (Tyvar x) = Tyvar x /\ is_const_or_type p
  ==> MEM x (FV (LR_TYPE_SUBST s p)) -/
theorem FV_SUBSET_LR_TYPE_SUBST_id (x : mlstring) (p : Node) (s : Subst) :
    MEM x (FV p) ∧ TYPE_SUBST s (Tyvar x) = Tyvar x ∧ is_const_or_type p → MEM x (FV (LR_TYPE_SUBST s p)) := by
  rintro ⟨hx, hs, hp⟩
  have hsub : SUBSET (LIST_TO_SET (FV (Sum.inl (Tyvar x) : Node))) (LIST_TO_SET (FV p)) := by
    simpa [SUBSET, LIST_TO_SET, FV, tyvars] using hx
  have hm := FV_LR_TYPE_SUBST_mono (Sum.inl (Tyvar x)) p s ⟨by trivial, hp, hsub⟩
  apply hm x
  simp [FV, LR_TYPE_SUBST, SUM_MAP, hs, tyvars, LIST_TO_SET]

/- HOL4: !s s' vars. equal_ts_on s s' vars ==> equiv_ts_on s s' vars -/
theorem equal_ts_on_imp_equiv_ts_on :
    ∀ s s' vars, equal_ts_on s s' vars → equiv_ts_on s s' vars := by
  intro s s' vars h
  refine ⟨[], ?_, ?_⟩
  · simp [var_renaming, rename_bij, EVERY, ALL_DISTINCT]
  · have he : Prod.map (TYPE_SUBST ([] : Subst)) (id : type → type) = id := by
      funext p
      simp [Prod.map, TYPE_SUBST_NIL]
    simpa [he] using h

/- HOL4: !s s' t. equal_ts_on s s' (tyvars t) <=> TYPE_SUBST s t = TYPE_SUBST s' t -/
theorem equal_ts_on_tyvars :
    ∀ s s' t, equal_ts_on s s' (tyvars t) ↔ TYPE_SUBST s t = TYPE_SUBST s' t := by
  intro s s' t
  simpa [equal_ts_on, TYPE_SUBST, eq_comm] using (TYPE_SUBST_tyvars t s s').symm

/- HOL4: !s s' t. equiv_ts_on s s' (tyvars t)
  <=> ?e. var_renaming e /\ TYPE_SUBST s t = TYPE_SUBST e (TYPE_SUBST s' t) -/
theorem equiv_ts_on_tyvars :
    ∀ s s' t, equiv_ts_on s s' (tyvars t) ↔
      ∃ e, var_renaming e ∧ TYPE_SUBST s t = TYPE_SUBST e (TYPE_SUBST s' t) := by
  intro s s' t
  simp only [equiv_ts_on, equal_ts_on_tyvars, TYPE_SUBST_compose]

/- HOL4: !s s' m l. equiv_ts_on s s' (tyvars $ Tyapp m l)
  ==> EVERY (λx. equiv_ts_on s s' $ tyvars x) l -/
theorem equiv_ts_on_tyvars_Tyapp :
    ∀ s s' m l, equiv_ts_on s s' (tyvars (Tyapp m l)) → EVERY (fun x => equiv_ts_on s s' (tyvars x)) l := by
  intro s s' m l h
  obtain ⟨e, he, ht⟩ := (equiv_ts_on_tyvars _ _ _).mp h
  simp only [TYPE_SUBST, type.Tyapp.injEq, true_and, MAP, List.map_map] at ht
  apply (_root_.Aux.M15PartA.every_mem _ _).mpr
  intro t htmem
  apply (equiv_ts_on_tyvars _ _ _).mpr
  exact ⟨e, he, (List.map_inj_left.mp ht) t htmem⟩

/- HOL4: !s s' t. is_const_or_type t ==> (equal_ts_on s s' (FV t) <=> LR_TYPE_SUBST s t = LR_TYPE_SUBST s' t) -/
theorem equal_ts_on_FV :
    ∀ s s' t, is_const_or_type t → (equal_ts_on s s' (FV t) ↔ LR_TYPE_SUBST s t = LR_TYPE_SUBST s' t) := by
  intro s s' t h
  cases t with
  | inl t => simpa [FV, LR_TYPE_SUBST, SUM_MAP] using equal_ts_on_tyvars s s' t
  | inr t =>
    cases t <;> simp_all [is_const_or_type, FV, tvars, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, equal_ts_on_tyvars]

/- HOL4: !t s s'. is_const_or_type t ==>
  (LR_TYPE_SUBST s t = LR_TYPE_SUBST s' t)
  = !x. MEM x (FV t) ==> (TYPE_SUBST s (Tyvar x) = TYPE_SUBST s' (Tyvar x)) -/
theorem LR_TYPE_SUBST_tyvars :
    ∀ t s s', is_const_or_type t → (LR_TYPE_SUBST s t = LR_TYPE_SUBST s' t ↔ ∀ x, MEM x (FV t) →
        TYPE_SUBST s (Tyvar x) = TYPE_SUBST s' (Tyvar x)) := by
  intro t s s' h
  exact (equal_ts_on_FV s s' t h).symm

/- HOL4: !s s' t. is_const_or_type t ==> (equiv_ts_on s s' (FV t)
  <=> ?e. var_renaming e /\ LR_TYPE_SUBST s t = LR_TYPE_SUBST e (LR_TYPE_SUBST s' t)) -/
theorem equiv_ts_on_FV :
    ∀ s s' t, is_const_or_type t →
      (equiv_ts_on s s' (FV t) ↔
        ∃ e, var_renaming e ∧ LR_TYPE_SUBST s t = LR_TYPE_SUBST e (LR_TYPE_SUBST s' t)) := by
  intro s s' t h
  simp only [equiv_ts_on, equal_ts_on_FV _ _ t h, ← LR_TYPE_SUBST_compose _ _ _ h]

/- HOL4: !t r s. is_const_or_type t
  ==> equiv_ts_on (MAP (TYPE_SUBST s ## I) r ++ s) r (FV t)
    = equiv_ts_on s [] (FV $ LR_TYPE_SUBST r t) -/
theorem equiv_ts_on_NIL_LR_TYPE_SUBST :
    ∀ t r s, is_const_or_type t → (equiv_ts_on (MAP (PAIR_MAP (TYPE_SUBST s) I) r ++ s) r (FV t) ↔
        equiv_ts_on s [] (FV (LR_TYPE_SUBST r t))) := by
  intro t r s ht
  rw [equiv_ts_on_FV _ _ _ ht, equiv_ts_on_FV _ _ _ (LR_TYPE_SUBST_type_preserving t r ht)]
  change (∃ e, var_renaming e ∧ LR_TYPE_SUBST (r.map (Prod.map (TYPE_SUBST s) id) ++ s) t =
    LR_TYPE_SUBST e (LR_TYPE_SUBST r t)) ↔ _
  rw [← LR_TYPE_SUBST_compose r s t ht, LR_TYPE_SUBST_NIL _ (LR_TYPE_SUBST_type_preserving t r ht)]

/- HOL4: (!s' s vars. equiv_ts_on s' (MAP (TYPE_SUBST s ## I) [] ++ s) vars = equiv_ts_on s' s vars)
  /\ !s' s vars. equiv_ts_on s' (MAP (TYPE_SUBST [] ## I) s ++ []) vars = equiv_ts_on s' s vars -/
theorem equiv_ts_on_compose_NIL :
    (∀ s' s vars, equiv_ts_on s' (MAP (PAIR_MAP (TYPE_SUBST s) I) [] ++ s) vars ↔ equiv_ts_on s' s vars) ∧
      ∀ s' s vars, equiv_ts_on s' (MAP (PAIR_MAP (TYPE_SUBST []) I) s ++ []) vars ↔ equiv_ts_on s' s vars := by
  have he : PAIR_MAP (TYPE_SUBST ([] : Subst)) (I : type → type) = id := by
    funext p
    simp [PAIR_MAP, Prod.map, I, TYPE_SUBST_NIL]
  simp [he, MAP]

/- HOL4: !r r' s t. is_const_or_type t
  ==> equiv_ts_on r r' (FV $ LR_TYPE_SUBST s t)
    = equiv_ts_on (MAP (TYPE_SUBST r ## I) s ++ r) (MAP (TYPE_SUBST r' ## I) s ++ r') (FV t) -/
theorem equiv_ts_on_FV_LR_TYPE_SUBST :
    ∀ r r' s t, is_const_or_type t → (equiv_ts_on r r' (FV (LR_TYPE_SUBST s t)) ↔
        equiv_ts_on (MAP (PAIR_MAP (TYPE_SUBST r) I) s ++ r) (MAP (PAIR_MAP (TYPE_SUBST r') I) s ++ r')
        (FV t)) := by
  intro r r' s t ht
  rw [equiv_ts_on_FV _ _ _ (LR_TYPE_SUBST_type_preserving t s ht), equiv_ts_on_FV _ _ _ ht]
  change _ ↔ ∃ e, var_renaming e ∧
    LR_TYPE_SUBST (s.map (Prod.map (TYPE_SUBST r) id) ++ r) t =
    LR_TYPE_SUBST e (LR_TYPE_SUBST (s.map (Prod.map (TYPE_SUBST r') id) ++ r') t)
  rw [← LR_TYPE_SUBST_compose s r t ht, ← LR_TYPE_SUBST_compose s r' t ht]

/- HOL4: !s vars. equal_ts_on s s vars -/
theorem equal_ts_on_refl :
    ∀ s vars, equal_ts_on s s vars := by
  intro s vars x hx
  rfl

/- HOL4: !s vars. equiv_ts_on s s vars -/
theorem equiv_ts_on_refl :
    ∀ s vars, equiv_ts_on s s vars := by
  intro s vars
  exact equal_ts_on_imp_equiv_ts_on s s vars (equal_ts_on_refl s vars)

/- HOL4: !s' s vars. equal_ts_on s' s vars = equal_ts_on s s' vars -/
theorem equal_ts_on_symm :
    ∀ s' s vars, equal_ts_on s' s vars ↔ equal_ts_on s s' vars := by
  intro s' s vars
  exact ⟨fun h x hx => (h x hx).symm, fun h x hx => (h x hx).symm⟩

/- HOL4: !s t. var_renaming s /\ is_const_or_type t
  ==> LR_TYPE_SUBST (MAP SWAP s) (LR_TYPE_SUBST s t) = t -/
theorem var_renaming_SWAP_LR_id :
    ∀ s t, var_renaming s ∧ is_const_or_type t → LR_TYPE_SUBST (MAP SWAP s) (LR_TYPE_SUBST s t) = t := by
  intro s t h
  cases t with
  | inl t => exact congrArg Sum.inl (var_renaming_SWAP_id s t h.1)
  | inr t => cases t <;> simp_all [is_const_or_type, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, var_renaming_SWAP_id]

/- HOL4: !s t t'. var_renaming s /\ is_const_or_type t /\ LR_TYPE_SUBST s t = t'
  ==> t = LR_TYPE_SUBST (MAP SWAP s) t' -/
theorem var_renaming_SWAP_LR_id' :
    ∀ s t t', var_renaming s ∧ is_const_or_type t ∧ LR_TYPE_SUBST s t = t' → t = LR_TYPE_SUBST (MAP SWAP s) t' := by
  rintro s t t' ⟨hs, ht, rfl⟩
  exact (var_renaming_SWAP_LR_id s t ⟨hs, ht⟩).symm

/- HOL4: !s' s vars. equiv_ts_on s' s vars = equiv_ts_on s s' vars -/
theorem equiv_ts_on_symm :
    ∀ s' s vars, equiv_ts_on s' s vars ↔ equiv_ts_on s s' vars := by
  have hs : ∀ s' s vars, equiv_ts_on s' s vars → equiv_ts_on s s' vars := by
    rintro s' s vars ⟨e, he, h⟩
    refine ⟨MAP SWAP e, var_renaming_SWAP_IMP e he, ?_⟩
    intro x hx
    have hh := h x hx
    rw [← TYPE_SUBST_compose] at hh ⊢
    rw [hh, var_renaming_SWAP_id e _ he]
  exact fun s' s vars => ⟨hs s' s vars, hs s s' vars⟩

/- HOL4: !s1 s2 s3 vars. equal_ts_on s1 s2 vars /\ equal_ts_on s2 s3 vars
  ==> equal_ts_on s1 s3 vars -/
theorem equal_ts_on_trans :
    ∀ s1 s2 s3 vars, equal_ts_on s1 s2 vars ∧ equal_ts_on s2 s3 vars → equal_ts_on s1 s3 vars := by
  intro s1 s2 s3 vars h x hx
  exact (h.1 x hx).trans (h.2 x hx)

/- HOL4: !s1 s2 s3 vars. equiv_ts_on s1 s2 vars /\ equiv_ts_on s2 s3 vars
  ==> equiv_ts_on s1 s3 vars -/
theorem equiv_ts_on_trans :
    ∀ s1 s2 s3 vars, equiv_ts_on s1 s2 vars ∧ equiv_ts_on s2 s3 vars → equiv_ts_on s1 s3 vars := by
  rintro s1 s2 s3 vars ⟨⟨e, he, h⟩, ⟨f, hf, h'⟩⟩
  refine ⟨clean_tysubst (f.map (Prod.map (TYPE_SUBST e) id) ++ e), var_renaming_compose f e ⟨he, hf⟩, ?_⟩
  intro x hx
  have h1 := h x hx
  have h2 := h' x hx
  rw [← TYPE_SUBST_compose] at h1 h2 ⊢
  rw [← clean_tysubst_TYPE_SUBST_eq]
  rw [← TYPE_SUBST_compose, ← h2]
  exact h1

/- HOL4: !e s s' vars. var_renaming e
  ==> equiv_ts_on s (MAP (TYPE_SUBST e ## I) s' ++ e) vars = equiv_ts_on s s' vars -/
theorem equiv_ts_on_compose :
    ∀ e s s' vars, var_renaming e → (equiv_ts_on s (MAP (PAIR_MAP (TYPE_SUBST e) I) s' ++ e) vars ↔
        equiv_ts_on s s' vars) := by
  intro e s s' vars he
  have h : equiv_ts_on (MAP (PAIR_MAP (TYPE_SUBST e) I) s' ++ e) s' vars :=
    ⟨e, he, equal_ts_on_refl _ _⟩
  exact ⟨fun hs => equiv_ts_on_trans _ _ _ _ ⟨hs, h⟩,
    fun hs => equiv_ts_on_trans _ _ _ _ ⟨hs, (equiv_ts_on_symm _ _ _).mp h⟩⟩

/- HOL4: !s s' vars vars'.  equal_ts_on s s' vars /\ set vars' ⊆ set vars
  ==> equal_ts_on s s' vars' -/
theorem equal_ts_on_subset :
    ∀ s s' vars vars', equal_ts_on s s' vars ∧ SUBSET (LIST_TO_SET vars') (LIST_TO_SET vars) →
      equal_ts_on s s' vars' := by
  intro s s' vars vars' h x hx
  exact h.1 x (h.2 x hx)

/- HOL4: !s s' vars vars'.  equiv_ts_on s s' vars /\ set vars' ⊆ set vars
  ==> equiv_ts_on s s' vars' -/
theorem equiv_ts_on_subset :
    ∀ s s' vars vars', equiv_ts_on s s' vars ∧ SUBSET (LIST_TO_SET vars') (LIST_TO_SET vars) →
      equiv_ts_on s s' vars' := by
  rintro s s' vars vars' ⟨⟨e, he, h⟩, hs⟩
  exact ⟨e, he, equal_ts_on_subset _ _ _ _ ⟨h, hs⟩⟩

/- HOL4: !s s' t. is_const_or_type t ==> equal_ts_on s s' (FV t)
  = equal_ts_on s (FILTER ((λx. MEM x (MAP Tyvar (FV t))) o SND) s') (FV t) -/
theorem equal_ts_on_FILTER :
    ∀ s s' t, is_const_or_type t →
      (equal_ts_on s s' (FV t) ↔
        equal_ts_on s (FILTER ((fun x => MEM x (MAP Tyvar (FV t))) ∘ Prod.snd) s') (FV t)) := by
  intro s s' t ht
  rw [equal_ts_on_FV _ _ t ht, equal_ts_on_FV _ _ t ht, ← LR_TYPE_SUBST_wlog_eq'' t s' ht]

/- HOL4: !p s s' r. is_const_or_type p ==>
  equal_ts_on s s' (FV (LR_TYPE_SUBST r p)) =
  equal_ts_on (MAP ((TYPE_SUBST s) ## I) r ++ s) (MAP ((TYPE_SUBST s') ## I) r ++ s')  (FV p) -/
theorem equal_ts_on_FV_LR_TYPE_SUBST :
    ∀ p s s' r, is_const_or_type p → (equal_ts_on s s' (FV (LR_TYPE_SUBST r p)) ↔
        equal_ts_on (MAP (PAIR_MAP (TYPE_SUBST s) I) r ++ s) (MAP (PAIR_MAP (TYPE_SUBST s') I) r ++ s')
        (FV p)) := by
  intro p s s' r hp
  change equal_ts_on s s' (FV (LR_TYPE_SUBST r p)) ↔
    equal_ts_on (r.map (Prod.map (TYPE_SUBST s) id) ++ s) (r.map (Prod.map (TYPE_SUBST s') id) ++ s') (FV p)
  rw [equal_ts_on_FV _ _ _ (LR_TYPE_SUBST_type_preserving p r hp), equal_ts_on_FV _ _ _ hp,
    ← LR_TYPE_SUBST_compose _ _ _ hp, ← LR_TYPE_SUBST_compose _ _ _ hp]

/- HOL4: !s s' vars1 vars2 vars. (set vars1 ∪ set vars2) = set vars
    /\ equal_ts_on s s' vars1 /\ equal_ts_on s s' vars2
    ==> equal_ts_on s s' vars -/
theorem equal_ts_on_split :
    ∀ s s' vars1 vars2 vars, UNION (LIST_TO_SET vars1) (LIST_TO_SET vars2) = LIST_TO_SET vars ∧
      equal_ts_on s s' vars1 ∧ equal_ts_on s s' vars2 → equal_ts_on s s' vars := by
  rintro s s' vars1 vars2 vars ⟨he, h1, h2⟩ x hx
  have hm : UNION (LIST_TO_SET vars1) (LIST_TO_SET vars2) x := by rw [he]; exact hx
  exact hm.elim (h1 x) (h2 x)

/- HOL4: !s s' vars vars'.  equal_ts_on s s' (list_complement vars vars')
    /\ equal_ts_on s s' (list_inter vars vars')
    ==> equal_ts_on s s' vars -/
theorem equal_ts_on_complement :
    ∀ s s' vars vars', equal_ts_on s s' (holSyntaxRenaming.list_complement vars vars') ∧
      equal_ts_on s s' (list_inter vars vars') → equal_ts_on s s' vars := by
  rintro s s' vars vars' ⟨h, h'⟩ x hx
  by_cases hm : x ∈ vars'
  · apply h' x
    exact (_root_.Aux.M15PartA.mem_filter _ _ _).mpr ⟨hm, hx⟩
  · apply h x
    exact (_root_.Aux.M15PartA.mem_filter _ _ _).mpr ⟨hx, hm⟩

/- HOL4: !r r' s ty. var_renaming s
  /\ equiv_ts_on r (MAP (TYPE_SUBST r' ## I) s ++ r') (tyvars ty)
  /\ equiv_ts_on r [] (tyvars ty)
  ==> equiv_ts_on r' [] (tyvars (TYPE_SUBST s ty)) -/
theorem equiv_ts_on_TYPE_SUBST :
    ∀ r r' s ty, var_renaming s ∧ equiv_ts_on r (MAP (PAIR_MAP (TYPE_SUBST r') I) s ++ r') (tyvars ty) ∧
      equiv_ts_on r [] (tyvars ty) → equiv_ts_on r' [] (tyvars (TYPE_SUBST s ty)) := by
  rintro r r' s ty ⟨hs, hr, hi⟩
  have hh := equiv_ts_on_trans _ _ _ _ ⟨(equiv_ts_on_symm _ _ _).mp hr, hi⟩
  obtain ⟨e, he, ht⟩ := (equiv_ts_on_tyvars _ [] ty).mp hh
  change TYPE_SUBST (s.map (Prod.map (TYPE_SUBST r') id) ++ r') ty = _ at ht
  rw [← TYPE_SUBST_compose, TYPE_SUBST_NIL] at ht
  apply (equiv_ts_on_tyvars r' [] (TYPE_SUBST s ty)).mpr
  refine ⟨clean_tysubst ((MAP SWAP s).map (Prod.map (TYPE_SUBST e) id) ++ e),
    var_renaming_compose (MAP SWAP s) e ⟨he, var_renaming_SWAP_IMP s hs⟩, ?_⟩
  rw [TYPE_SUBST_NIL, ← clean_tysubst_TYPE_SUBST_eq, ← TYPE_SUBST_compose,
    var_renaming_SWAP_id s ty hs]
  exact ht

/- HOL4: !r r' s p. is_const_or_type p /\ var_renaming s
  /\ equiv_ts_on r (MAP (TYPE_SUBST r' ## I) s ++ r') (FV p)
  /\ equiv_ts_on r [] (FV p)
  ==> equiv_ts_on r' [] (FV (LR_TYPE_SUBST s p)) -/
theorem equiv_ts_on_LR_TYPE_SUBST :
    ∀ r r' s p, is_const_or_type p ∧ var_renaming s ∧
      equiv_ts_on r (MAP (PAIR_MAP (TYPE_SUBST r') I) s ++ r') (FV p) ∧ equiv_ts_on r [] (FV p) →
      equiv_ts_on r' [] (FV (LR_TYPE_SUBST s p)) := by
  rintro r r' s p ⟨hp, hs, h, h'⟩
  rcases _root_.Aux.M15PartA.node_cases p hp with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    simpa [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, FV, tvars]
      using equiv_ts_on_TYPE_SUBST r r' s t ⟨hs, h, h'⟩

/- HOL4: !r s t. var_renaming s /\ is_const_or_type t
  ==> equiv_ts_on r s (FV t) = equiv_ts_on r [] (FV t) -/
theorem equiv_ts_on_var_renaming2 :
    ∀ r s t, var_renaming s ∧ is_const_or_type t → (equiv_ts_on r s (FV t) ↔ equiv_ts_on r [] (FV t)) := by
  intro r s t h
  simpa using equiv_ts_on_compose s r [] (FV t) h.1

/- HOL4: !s r t. var_renaming s /\ is_const_or_type t
  ==> equiv_ts_on r [] (FV $ LR_TYPE_SUBST s t)
    = equiv_ts_on (MAP (TYPE_SUBST r ## I) s ++ r) [] (FV t) -/
theorem equiv_ts_on_NIL_var_renaming1 :
    ∀ s r t, var_renaming s ∧ is_const_or_type t → (equiv_ts_on r [] (FV (LR_TYPE_SUBST s t)) ↔
        equiv_ts_on (MAP (PAIR_MAP (TYPE_SUBST r) I) s ++ r) [] (FV t)) := by
  rintro s r t ⟨hs, ht⟩
  exact (equiv_ts_on_NIL_LR_TYPE_SUBST t s r ht).symm.trans
    (equiv_ts_on_var_renaming2 _ s t ⟨hs, ht⟩)

/- HOL4: ⊢ ∀s r t. var_renaming s ∧ is_const_or_type t ⇒ (equiv_ts_on [] r (FV (LR_TYPE_SUBST s t)) ⇔ equiv_ts_on [] (MAP (TYPE_SUBST r ## I) s ++ r) (FV t)) -/
theorem equiv_ts_on_NIL_var_renaming2 :
    ∀ s r t, var_renaming s ∧ is_const_or_type t → (equiv_ts_on [] r (FV (LR_TYPE_SUBST s t)) ↔
        equiv_ts_on [] (MAP (PAIR_MAP (TYPE_SUBST r) I) s ++ r) (FV t)) := by
  intro s r t h
  exact (equiv_ts_on_symm _ _ _).trans
    ((equiv_ts_on_NIL_var_renaming1 s r t h).trans (equiv_ts_on_symm _ _ _))

/- HOL4: !x. is_const_or_type x ==> equiv x x -/
theorem equiv_refl :
    ∀ x, is_const_or_type x → equiv x x := by
  intro x hx
  refine ⟨[], ?_, (LR_TYPE_SUBST_NIL x hx).symm⟩
  simp [var_renaming, rename_bij, EVERY, ALL_DISTINCT]

/- HOL4: is_const_or_type x /\ equiv y x ==> is_const_or_type y -/
theorem equiv_is_const_or_type (x y : Node) :
    is_const_or_type x ∧ equiv y x → is_const_or_type y := by
  rintro ⟨hx, s, hs, rfl⟩
  exact LR_TYPE_SUBST_type_preserving x s hx

/- HOL4: !x y. is_const_or_type y /\ equiv x y ==> equiv y x -/
theorem equiv_symm_imp :
    ∀ x y, is_const_or_type y ∧ equiv x y → equiv y x := by
  rintro x y ⟨hy, s, hs, rfl⟩
  exact ⟨MAP SWAP s, var_renaming_SWAP_IMP s hs, (var_renaming_SWAP_LR_id s y ⟨hs, hy⟩).symm⟩

/- HOL4: !x y. is_const_or_type x /\ is_const_or_type y
  ==> equiv x y = equiv y x -/
theorem equiv_symm :
    ∀ x y, is_const_or_type x ∧ is_const_or_type y → (equiv x y ↔ equiv y x) := by
  intro x y h
  exact ⟨fun he => equiv_symm_imp x y ⟨h.2, he⟩, fun he => equiv_symm_imp y x ⟨h.1, he⟩⟩

/- HOL4: !x y z. is_const_or_type x /\ is_const_or_type y /\ is_const_or_type z
  /\ equiv x y /\ equiv y z ==> equiv x z -/
theorem equiv_trans :
    ∀ x y z, is_const_or_type x ∧ is_const_or_type y ∧ is_const_or_type z ∧ equiv x y ∧ equiv y z → equiv x z := by
  rintro x y z ⟨hx, hy, hz, ⟨s, hs, hxy⟩, ⟨r, hr, hyz⟩⟩
  refine ⟨clean_tysubst (MAP (PAIR_MAP (TYPE_SUBST s) I) r ++ s), var_renaming_compose r s ⟨hs, hr⟩, ?_⟩
  rw [hxy, hyz, LR_TYPE_SUBST_compose r s z hz]
  exact clean_tysubst_LR_TYPE_SUBST_eq z _ hz

/- HOL4: !x s. is_const_or_type x
  ==> equiv x (LR_TYPE_SUBST s x) = equiv_ts_on [] s (FV x) -/
theorem equiv_equiv_ts_on2 :
    ∀ x s, is_const_or_type x → (equiv x (LR_TYPE_SUBST s x) ↔ equiv_ts_on [] s (FV x)) := by
  intro x s hx
  simpa [equiv, LR_TYPE_SUBST_NIL x hx] using (equiv_ts_on_FV [] s x hx).symm

/- HOL4: !x s s'. is_const_or_type x
  ==> equiv (LR_TYPE_SUBST s x) (LR_TYPE_SUBST s' x) = equiv_ts_on s s' (FV x) -/
theorem equiv_equiv_ts_on :
    ∀ x s s', is_const_or_type x → (equiv (LR_TYPE_SUBST s x) (LR_TYPE_SUBST s' x) ↔ equiv_ts_on s s' (FV x)) := by
  intro x s s' hx
  exact (equiv_ts_on_FV s s' x hx).symm

/- HOL4: !s x y. is_const_or_type x /\ is_const_or_type y /\ var_renaming s
  ==> equiv (LR_TYPE_SUBST s x) y = equiv x y -/
theorem equiv_LR_TYPE_SUBST1 :
    ∀ s x y, is_const_or_type x ∧ is_const_or_type y ∧ var_renaming s →
      (equiv (LR_TYPE_SUBST s x) y ↔ equiv x y) := by
  intro s x y ⟨hx, hy, hs⟩
  have he : equiv (LR_TYPE_SUBST s x) x := ⟨s, hs, rfl⟩
  have hsx := LR_TYPE_SUBST_type_preserving x s hx
  exact ⟨fun h => equiv_trans x _ y ⟨hx, hsx, hy, equiv_symm_imp _ _ ⟨hx, he⟩, h⟩,
    fun h => equiv_trans _ x y ⟨hsx, hx, hy, he, h⟩⟩

/- HOL4: !s x y. is_const_or_type x /\ is_const_or_type y /\ var_renaming s
  ==> equiv x (LR_TYPE_SUBST s y) = equiv x y -/
theorem equiv_LR_TYPE_SUBST2 :
    ∀ s x y, is_const_or_type x ∧ is_const_or_type y ∧ var_renaming s →
      (equiv x (LR_TYPE_SUBST s y) ↔ equiv x y) := by
  intro s x y ⟨hx, hy, hs⟩
  rw [equiv_symm _ _ ⟨hx, LR_TYPE_SUBST_type_preserving y s hy⟩,
    equiv_LR_TYPE_SUBST1 s y x ⟨hy, hx, hs⟩, equiv_symm _ _ ⟨hy, hx⟩]

/- HOL4: wf_pqs (l ++ l') <=> wf_pqs l /\ wf_pqs l' -/
theorem wf_pqs_APPEND (l l' : List (Node × Node)) :
    wf_pqs (l ++ l') ↔ wf_pqs l ∧ wf_pqs l' := by
  simp only [wf_pqs, _root_.Aux.M15PartA.every_mem, List.mem_append]
  constructor
  · intro h; exact ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩
  · rintro ⟨h, h'⟩ x (hx | hx)
    · exact h x hx
    · exact h' x hx

/- HOL4: wf_pqs (h::t) <=> is_const_or_type (FST h) /\ is_const_or_type (SND h) /\ wf_pqs t -/
theorem wf_pqs_CONS (h : Node × Node) (t : List (Node × Node)) :
    wf_pqs (h :: t) ↔ is_const_or_type (Prod.fst h) ∧ is_const_or_type (Prod.snd h) ∧ wf_pqs t := by
  simp [wf_pqs, EVERY, and_assoc]

/- HOL4: wf_pqs [] -/
theorem wf_pqs_simp :
    wf_pqs [] := by trivial

/- HOL4: !rs pqs i. sol_seq rs pqs /\ i < LENGTH pqs
  ==> is_const_or_type (FST (EL i pqs))
  /\ is_const_or_type (SND (EL i pqs)) -/
theorem sol_seq_is_const_or_type :
    ∀ rs pqs i, sol_seq rs pqs ∧ i < LENGTH pqs →
      is_const_or_type (Prod.fst (EL i pqs)) ∧ is_const_or_type (Prod.snd (EL i pqs)) := by
  intro rs pqs i h
  exact (_root_.Aux.M15PartA.every_mem _ _).mp h.1.1 _ (_root_.Aux.M15PartA.el_mem pqs i h.2)

/- HOL4: ⊢ ∀rs pqs i. sol_seq rs pqs ∧ i < LENGTH pqs ⇒ is_const_or_type (FST pqs❲i❳) -/
theorem sol_seq_is_const_or_type_FST :
    ∀ rs pqs i, sol_seq rs pqs ∧ i < LENGTH pqs → is_const_or_type (Prod.fst (EL i pqs)) := by
  intro rs pqs i h
  exact (sol_seq_is_const_or_type rs pqs i h).1

/- HOL4: ⊢ ∀rs pqs i. sol_seq rs pqs ∧ i < LENGTH pqs ⇒ is_const_or_type (SND pqs❲i❳) -/
theorem sol_seq_is_const_or_type_SND :
    ∀ rs pqs i, sol_seq rs pqs ∧ i < LENGTH pqs → is_const_or_type (Prod.snd (EL i pqs)) := by
  intro rs pqs i h
  exact (sol_seq_is_const_or_type rs pqs i h).2

/- HOL4: sol_seq rs pqs ==> LENGTH rs = LENGTH pqs -/
theorem sol_seq_LENGTH (rs : List Subst) (pqs : List (Node × Node)) :
    sol_seq rs pqs → LENGTH rs = LENGTH pqs := by
  exact fun h => h.2.1

/- HOL4: mg_sol_seq rs pqs ==> LENGTH rs = LENGTH pqs -/
theorem mg_sol_seq_LENGTH (rs : List Subst) (pqs : List (Node × Node)) :
    mg_sol_seq rs pqs → LENGTH rs = LENGTH pqs := by
  exact fun h => h.1.2.1

/- HOL4: !rs pqs k. sol_seq rs pqs /\
  k <= LENGTH rs ==> sol_seq (TAKE k rs) (TAKE k pqs) -/
theorem sol_seq_TAKE :
    ∀ rs pqs k, sol_seq rs pqs ∧ k ≤ LENGTH rs → sol_seq (TAKE k rs) (TAKE k pqs) := by
  rintro rs pqs k ⟨⟨hw, hl, hs⟩, hk⟩
  refine ⟨?_, by simp [hl], ?_⟩
  · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    intro x hx
    exact (_root_.Aux.M15PartA.every_mem _ _).mp hw x (List.mem_of_mem_take hx)
  · intro i hi
    have hik : i+1 < k := Nat.lt_of_lt_of_le hi (List.length_take_le _ _)
    have hil : i+1 < rs.length := by have hkr : k ≤ rs.length := hk; omega
    have hi0 : i < k := by omega
    simp only [_root_.Aux.M15PartA.el_take _ _ _ hik, _root_.Aux.M15PartA.el_take _ i k hi0]
    exact hs i hil

/- HOL4: !rs pqs k. sol_seq rs pqs /\ k <= LENGTH rs
  ==> sol_seq (DROP k rs) (DROP k pqs) -/
theorem sol_seq_DROP :
    ∀ rs pqs k, sol_seq rs pqs ∧ k ≤ LENGTH rs → sol_seq (DROP k rs) (DROP k pqs) := by
  rintro rs pqs k ⟨⟨hw, hl, hs⟩, hk⟩
  refine ⟨?_, by simp [hl], ?_⟩
  · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    intro x hx
    exact (_root_.Aux.M15PartA.every_mem _ _).mp hw x (List.mem_of_mem_drop hx)
  · intro i hi
    simp only [_root_.Aux.M15PartA.el_drop]
    have hi' : k+i+1 < rs.length := by simp only [List.length_drop] at hi; omega
    simpa [Nat.add_assoc] using hs (k+i) hi'

/- HOL4: !rs rs' pqs pqs'. sol_seq rs pqs /\ sol_seq rs' pqs'
  /\ LR_TYPE_SUBST (LAST rs) (SND $ LAST pqs)
    = LR_TYPE_SUBST (HD rs') (FST $ HD pqs')
  ==> sol_seq (rs++rs') (pqs++pqs') -/
theorem sol_seq_APPEND_imp :
    ∀ rs rs' pqs pqs', sol_seq rs pqs ∧ sol_seq rs' pqs' ∧
      LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs)) = LR_TYPE_SUBST (HD rs') (Prod.fst (HD pqs')) →
      sol_seq (rs ++ rs') (pqs ++ pqs') := by
  rintro rs rs' pqs pqs' ⟨hs, ht, hb⟩
  have hl := hs.2.1
  have hl' := ht.2.1
  refine ⟨(wf_pqs_APPEND _ _).mpr ⟨hs.1, ht.1⟩, by simp [hl, hl'], ?_⟩
  intro i hi
  by_cases hlt : i+1 < rs.length
  · rw [_root_.Aux.M15PartA.el_append_left rs rs' i (by omega),
      _root_.Aux.M15PartA.el_append_left pqs pqs' i (by omega),
      _root_.Aux.M15PartA.el_append_left rs rs' (i+1) hlt,
      _root_.Aux.M15PartA.el_append_left pqs pqs' (i+1) (by omega)]
    exact hs.2.2 i hlt
  · by_cases he : i+1 = rs.length
    · have hr : rs ≠ [] := by intro h; simp [h] at he
      have hp : pqs ≠ [] := by
        intro h
        have hz : rs.length = 0 := by simpa [h] using hl
        omega
      have ei : i = rs.length-1 := by omega
      have ep : i = pqs.length-1 := by omega
      rw [_root_.Aux.M15PartA.el_append_left rs rs' i (by omega),
        _root_.Aux.M15PartA.el_append_left pqs pqs' i (by omega)]
      rw [show EL i rs = LAST rs by rw [_root_.Aux.M15PartA.last_el rs hr, ei],
        show EL i pqs = LAST pqs by rw [_root_.Aux.M15PartA.last_el pqs hp, ep]]
      have he' : i+1 = pqs.length := he.trans hl
      rw [he, show rs.length = rs.length+0 by omega,
        _root_.Aux.M15PartA.el_append_right]
      rw [show rs.length+0 = pqs.length+0 by omega,
        _root_.Aux.M15PartA.el_append_right]
      exact hb
    · have hge : rs.length ≤ i := by omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      have hj : j+1 < rs'.length := by simp only [List.length_append] at hi; omega
      rw [Nat.add_assoc,
        _root_.Aux.M15PartA.el_append_right rs rs' j,
        _root_.Aux.M15PartA.el_append_right rs rs' (j+1)]
      rw [hl, _root_.Aux.M15PartA.el_append_right pqs pqs' j,
        _root_.Aux.M15PartA.el_append_right pqs pqs' (j+1)]
      exact ht.2.2 j hj

/- HOL4: !rs pqs i. mg_sol_seq rs pqs /\ i < LENGTH pqs
  ==> is_const_or_type (FST (EL i pqs))
  /\ is_const_or_type (SND (EL i pqs)) -/
theorem mg_sol_seq_is_const_or_type :
    ∀ rs pqs i, mg_sol_seq rs pqs ∧ i < LENGTH pqs →
      is_const_or_type (Prod.fst (EL i pqs)) ∧ is_const_or_type (Prod.snd (EL i pqs)) := by
  intro rs pqs i h
  exact sol_seq_is_const_or_type rs pqs i ⟨h.1.1, h.2⟩

/- HOL4: !rs pqs s. sol_seq rs pqs
  ==> sol_seq (MAP (λx. MAP (TYPE_SUBST s ## I) x ++ s) rs) pqs -/
theorem sol_seq_TYPE_SUBST :
    ∀ rs pqs s, sol_seq rs pqs → sol_seq (MAP (fun x => MAP (PAIR_MAP (TYPE_SUBST s) I) x ++ s) rs) pqs := by
  rintro rs pqs s h
  refine ⟨h.1, by simpa using h.2.1, ?_⟩
  intro i hi
  have hi' : i+1 < rs.length := by simpa using hi
  have hl : rs.length = pqs.length := h.2.1
  rw [_root_.Aux.M15PartA.el_map _ rs i (by omega), _root_.Aux.M15PartA.el_map _ rs (i+1) hi']
  change LR_TYPE_SUBST ((EL i rs).map (Prod.map (TYPE_SUBST s) id) ++ s) (EL i pqs).2 =
    LR_TYPE_SUBST ((EL (i+1) rs).map (Prod.map (TYPE_SUBST s) id) ++ s) (EL (i+1) pqs).1
  rw [← LR_TYPE_SUBST_compose _ _ _ (sol_seq_is_const_or_type_SND rs pqs i ⟨h, by change i < pqs.length; omega⟩),
    ← LR_TYPE_SUBST_compose _ _ _ (sol_seq_is_const_or_type_FST rs pqs (i+1) ⟨h, by change i+1 < pqs.length; omega⟩), h.2.2 i hi']

/- HOL4: !rs pqs s. var_renaming s
  /\ sol_seq (MAP (λx. MAP (TYPE_SUBST s ## I) x ++ s) rs) pqs
  ==> sol_seq rs pqs -/
theorem sol_seq_var_renaming :
    ∀ rs pqs s, var_renaming s ∧ sol_seq (MAP (fun x => MAP (PAIR_MAP (TYPE_SUBST s) I) x ++ s) rs) pqs →
      sol_seq rs pqs := by
  rintro rs pqs s ⟨hs, h⟩
  have hl : rs.length = pqs.length := by simpa using h.2.1
  refine ⟨h.1, hl, ?_⟩
  intro i hi
  have he := h.2.2 i (by simpa using hi)
  rw [_root_.Aux.M15PartA.el_map _ rs i (by omega), _root_.Aux.M15PartA.el_map _ rs (i+1) hi] at he
  have hw i (hi : i < pqs.length) := (_root_.Aux.M15PartA.every_mem _ _).mp h.1 _ (_root_.Aux.M15PartA.el_mem pqs i hi)
  change LR_TYPE_SUBST ((EL i rs).map (Prod.map (TYPE_SUBST s) id) ++ s) (EL i pqs).2 =
    LR_TYPE_SUBST ((EL (i+1) rs).map (Prod.map (TYPE_SUBST s) id) ++ s) (EL (i+1) pqs).1 at he
  rw [← LR_TYPE_SUBST_compose _ _ _ (hw i (by omega)).2,
    ← LR_TYPE_SUBST_compose _ _ _ (hw (i+1) (by omega)).1] at he
  have hh := congrArg (LR_TYPE_SUBST (MAP SWAP s)) he
  rw [var_renaming_SWAP_LR_id _ _ ⟨hs, LR_TYPE_SUBST_type_preserving _ _ (hw i (by omega)).2⟩,
    var_renaming_SWAP_LR_id _ _ ⟨hs, LR_TYPE_SUBST_type_preserving _ _ (hw (i+1) (by omega)).1⟩] at hh
  exact hh

/- HOL4: !rs pqs s. mg_sol_seq rs pqs /\ var_renaming s
  ==> mg_sol_seq (MAP (λx. MAP (TYPE_SUBST s ## I) x ++ s) rs) pqs -/
theorem mg_sol_seq_var_renaming :
    ∀ rs pqs s, mg_sol_seq rs pqs ∧ var_renaming s →
      mg_sol_seq (MAP (fun x => MAP (PAIR_MAP (TYPE_SUBST s) I) x ++ s) rs) pqs := by
  rintro rs ps s ⟨h, hs⟩
  refine ⟨sol_seq_TYPE_SUBST rs ps s h.1, ?_⟩
  intro ts ht
  obtain ⟨es, hl, he⟩ := h.2 ts ht
  refine ⟨es.map (fun e => (MAP SWAP s).map (Prod.map (TYPE_SUBST e) id) ++ e), by simp [hl], ?_⟩
  intro i hi
  have hi' : i < rs.length := by simpa using hi
  rw [_root_.Aux.M15PartA.el_map _ rs i hi',
    _root_.Aux.M15PartA.el_map _ es i (by omega)]
  intro x hx
  change TYPE_SUBST
    ((((EL i rs).map (Prod.map (TYPE_SUBST s) id) ++ s).map
      (Prod.map (TYPE_SUBST ((MAP SWAP s).map (Prod.map (TYPE_SUBST (EL i es)) id) ++ EL i es)) id) ++
      ((MAP SWAP s).map (Prod.map (TYPE_SUBST (EL i es)) id) ++ EL i es))) (Tyvar x) = _
  rw [← TYPE_SUBST_compose, ← TYPE_SUBST_compose, ← TYPE_SUBST_compose,
    var_renaming_SWAP_id s _ hs]
  simpa only [← TYPE_SUBST_compose] using he i hi' x hx

/- HOL4: !rs pqs s. mg_sol_seq (MAP (λx. MAP (TYPE_SUBST s ## I) x ++ s) rs) pqs
  /\ var_renaming s
  ==> mg_sol_seq rs pqs -/
theorem mg_sol_seq_var_renaming' :
    ∀ rs pqs s, mg_sol_seq (MAP (fun x => MAP (PAIR_MAP (TYPE_SUBST s) I) x ++ s) rs) pqs ∧ var_renaming s →
      mg_sol_seq rs pqs := by
  rintro rs ps s ⟨h, hs⟩
  refine ⟨sol_seq_var_renaming rs ps s ⟨hs, h.1⟩, ?_⟩
  intro ts ht
  obtain ⟨es, hl, he⟩ := h.2 ts ht
  have hlen : es.length = rs.length := by simpa using hl
  refine ⟨es.map (fun e => s.map (Prod.map (TYPE_SUBST e) id) ++ e), by simp [hlen], ?_⟩
  intro i hi
  have hei := he i (by simpa using hi)
  rw [_root_.Aux.M15PartA.el_map _ rs i hi] at hei
  rw [_root_.Aux.M15PartA.el_map _ es i (by omega)]
  intro x hx
  have hh := hei x hx
  change TYPE_SUBST (((EL i rs).map (Prod.map (TYPE_SUBST s) id) ++ s).map
      (Prod.map (TYPE_SUBST (EL i es)) id) ++ EL i es) (Tyvar x) = _ at hh
  rw [← TYPE_SUBST_compose, ← TYPE_SUBST_compose] at hh
  change TYPE_SUBST ((EL i rs).map (Prod.map (TYPE_SUBST (s.map (Prod.map (TYPE_SUBST (EL i es)) id) ++ EL i es)) id) ++
      (s.map (Prod.map (TYPE_SUBST (EL i es)) id) ++ EL i es)) (Tyvar x) = _
  rw [← TYPE_SUBST_compose, ← TYPE_SUBST_compose]
  exact hh

/- HOL4: !rs pqs r c. mg_sol_seq rs pqs
  ==> mg_sol_seq (MAP (λx. MAP (TYPE_SUBST (renn r c) ## I) x ++ (renn r c)) rs) pqs -/
theorem mg_sol_seq_TYPE_SUBST :
    ∀ rs pqs r c, mg_sol_seq rs pqs →
      mg_sol_seq (MAP (fun x => MAP (PAIR_MAP (TYPE_SUBST (renn r c)) I) x ++ renn r c) rs) pqs := by
  intro rs pqs r c h
  exact mg_sol_seq_var_renaming rs pqs (renn r c) ⟨h, renn_var_renaming r c⟩

/- HOL4: !pqs rs dep i.
  monotone dep
  /\ EVERY (UNCURRY dep) pqs
  /\ sol_seq rs pqs
  /\ i < LENGTH pqs ==>
      set(FV (LR_TYPE_SUBST (EL i rs) (SND (EL i pqs)))) ⊆ set(FV (LR_TYPE_SUBST (EL i rs) (FST (EL i pqs)))) -/
theorem sol_seq_FV_LR_TYPE_SUBST_SND_FST :
    ∀ pqs rs dep i, monotone dep ∧ EVERY (UNCURRY dep) pqs ∧ sol_seq rs pqs ∧ i < LENGTH pqs →
      SUBSET (LIST_TO_SET (FV (LR_TYPE_SUBST (EL i rs) (Prod.snd (EL i pqs)))))
        (LIST_TO_SET (FV (LR_TYPE_SUBST (EL i rs) (Prod.fst (EL i pqs))))) := by
  rintro ps rs dep i ⟨hm, hd, hs, hi⟩
  have hw := (_root_.Aux.M15PartA.every_mem _ _).mp hs.1 _ (_root_.Aux.M15PartA.el_mem ps i hi)
  have hdep := (_root_.Aux.M15PartA.every_mem _ _).mp hd _ (_root_.Aux.M15PartA.el_mem ps i hi)
  exact FV_LR_TYPE_SUBST_mono _ _ _ ⟨hw.2, hw.1,
    fun v hv => (_root_.Aux.M15PartA.every_mem _ _).mp (hm _ _ hdep) v hv⟩

/- HOL4: !pqs rs dep i j.
  monotone dep
  /\ EVERY (UNCURRY dep) pqs
  /\ sol_seq rs pqs
  /\ i < j /\ j < LENGTH pqs
  ==> set(FV (LR_TYPE_SUBST (EL j rs) (FST (EL j pqs)))) ⊆ set(FV (LR_TYPE_SUBST (EL i rs) (SND (EL i pqs)))) -/
theorem sol_seq_FV_LR_TYPE_SUBST_FST_j_SND_i :
    ∀ pqs rs dep i j, monotone dep ∧ EVERY (UNCURRY dep) pqs ∧ sol_seq rs pqs ∧ i < j ∧ j < LENGTH pqs →
      SUBSET (LIST_TO_SET (FV (LR_TYPE_SUBST (EL j rs) (Prod.fst (EL j pqs)))))
        (LIST_TO_SET (FV (LR_TYPE_SUBST (EL i rs) (Prod.snd (EL i pqs))))) := by
  intro ps rs dep i j
  induction j with
  | zero => rintro ⟨_, _, _, hi, _⟩; omega
  | succ j ih =>
    rintro ⟨hm, hd, hs, hij, hj⟩
    have hl := hs.2.1
    have he := hs.2.2 j (by change j+1 < rs.length; change j+1 < ps.length at hj; omega)
    rw [← he]
    by_cases h : i = j
    · subst j; exact fun v hv => hv
    · have hij' : i < j := by omega
      have hj' : j < LENGTH ps := by change j < ps.length; change j+1 < ps.length at hj; omega
      have h1 := sol_seq_FV_LR_TYPE_SUBST_SND_FST ps rs dep j ⟨hm, hd, hs, hj'⟩
      have h2 := ih ⟨hm, hd, hs, hij', hj'⟩
      exact fun v hv => h2 v (h1 v hv)

/- HOL4: !pqs rs dep i j s.
  monotone dep
  /\ EVERY (UNCURRY dep) pqs
  /\ sol_seq rs pqs
  /\ i < j /\ j < LENGTH pqs
  ==>
    set (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST  (EL j rs) (FST (EL j pqs)))))
    ⊆ set (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST (EL i rs) (SND (EL i pqs))))) -/
theorem sol_seq_FV_LR_TYPE_SUBST_LR_TYPE_SUBST_FST_j_SND_i :
    ∀ pqs rs dep i j s, monotone dep ∧ EVERY (UNCURRY dep) pqs ∧ sol_seq rs pqs ∧ i < j ∧ j < LENGTH pqs →
      SUBSET (LIST_TO_SET (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST (EL j rs) (Prod.fst (EL j pqs))))))
        (LIST_TO_SET (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST (EL i rs) (Prod.snd (EL i pqs)))))) := by
  rintro ps rs dep i j s ⟨hm, hd, hs, hij, hj⟩
  exact FV_LR_TYPE_SUBST_mono _ _ s
    ⟨LR_TYPE_SUBST_type_preserving _ _ (sol_seq_is_const_or_type_FST rs ps j ⟨hs, hj⟩),
    LR_TYPE_SUBST_type_preserving _ _ (sol_seq_is_const_or_type_SND rs ps i ⟨hs, by omega⟩),
    sol_seq_FV_LR_TYPE_SUBST_FST_j_SND_i ps rs dep i j ⟨hm, hd, hs, hij, hj⟩⟩

/- HOL4: !pqs rs dep i j.
  monotone dep
  /\ EVERY (UNCURRY dep) pqs
  /\ sol_seq rs pqs
  /\ i <= j /\ j < LENGTH pqs
  ==>
    set(FV (LR_TYPE_SUBST (EL j rs) (FST (EL j pqs))))
    ⊆ set(FV (LR_TYPE_SUBST (EL i rs) (FST (EL i pqs)))) -/
theorem sol_seq_FV_LR_TYPE_SUBST_FST_j_FST_i :
    ∀ pqs rs dep i j, monotone dep ∧ EVERY (UNCURRY dep) pqs ∧ sol_seq rs pqs ∧ i ≤ j ∧ j < LENGTH pqs →
      SUBSET (LIST_TO_SET (FV (LR_TYPE_SUBST (EL j rs) (Prod.fst (EL j pqs)))))
        (LIST_TO_SET (FV (LR_TYPE_SUBST (EL i rs) (Prod.fst (EL i pqs))))) := by
  rintro ps rs dep i j ⟨hm, hd, hs, hij, hj⟩
  by_cases he : i = j
  · subst j; exact fun v hv => hv
  · have h1 := sol_seq_FV_LR_TYPE_SUBST_FST_j_SND_i ps rs dep i j ⟨hm, hd, hs, by omega, hj⟩
    have h2 := sol_seq_FV_LR_TYPE_SUBST_SND_FST ps rs dep i ⟨hm, hd, hs, by omega⟩
    exact fun v hv => h2 v (h1 v hv)

/- HOL4: !pqs rs dep i j s.
  monotone dep
  /\ EVERY (UNCURRY dep) pqs
  /\ sol_seq rs pqs
  /\ i <= j /\ j < LENGTH pqs
  ==>
    set (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST  (EL j rs) (FST (EL j pqs)))))
    ⊆ set (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST (EL i rs) (FST (EL i pqs))))) -/
theorem sol_seq_FV_LR_TYPE_SUBST_LR_TYPE_SUBST_FST_j_FST_i :
    ∀ pqs rs dep i j s, monotone dep ∧ EVERY (UNCURRY dep) pqs ∧ sol_seq rs pqs ∧ i ≤ j ∧ j < LENGTH pqs →
      SUBSET (LIST_TO_SET (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST (EL j rs) (Prod.fst (EL j pqs))))))
        (LIST_TO_SET (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST (EL i rs) (Prod.fst (EL i pqs)))))) := by
  rintro ps rs dep i j s ⟨hm, hd, hs, hij, hj⟩
  exact FV_LR_TYPE_SUBST_mono _ _ s
    ⟨LR_TYPE_SUBST_type_preserving _ _ (sol_seq_is_const_or_type_FST rs ps j ⟨hs, hj⟩),
    LR_TYPE_SUBST_type_preserving _ _ (sol_seq_is_const_or_type_FST rs ps i ⟨hs, by omega⟩),
    sol_seq_FV_LR_TYPE_SUBST_FST_j_FST_i ps rs dep i j ⟨hm, hd, hs, hij, hj⟩⟩

/- HOL4: !pqs rs dep i j.
  monotone dep
  /\ EVERY (UNCURRY dep) pqs
  /\ sol_seq rs pqs
  /\ i <= j /\ j < LENGTH pqs
  ==>
    set(FV (LR_TYPE_SUBST (EL j rs) (SND (EL j pqs))))
    ⊆ set(FV (LR_TYPE_SUBST (EL i rs) (SND (EL i pqs)))) -/
theorem sol_seq_FV_LR_TYPE_SUBST_SND_j_SND_i :
    ∀ pqs rs dep i j, monotone dep ∧ EVERY (UNCURRY dep) pqs ∧ sol_seq rs pqs ∧ i ≤ j ∧ j < LENGTH pqs →
      SUBSET (LIST_TO_SET (FV (LR_TYPE_SUBST (EL j rs) (Prod.snd (EL j pqs)))))
        (LIST_TO_SET (FV (LR_TYPE_SUBST (EL i rs) (Prod.snd (EL i pqs))))) := by
  rintro ps rs dep i j ⟨hm, hd, hs, hij, hj⟩
  by_cases he : i = j
  · subst j; exact fun v hv => hv
  · have h1 := sol_seq_FV_LR_TYPE_SUBST_SND_FST ps rs dep j ⟨hm, hd, hs, hj⟩
    have h2 := sol_seq_FV_LR_TYPE_SUBST_FST_j_SND_i ps rs dep i j ⟨hm, hd, hs, by omega, hj⟩
    exact fun v hv => h2 v (h1 v hv)

/- HOL4: !pqs rs dep i j s.
  monotone dep
  /\ EVERY (UNCURRY dep) pqs
  /\ sol_seq rs pqs
  /\ i <= j /\ j < LENGTH pqs
  ==>
    set (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST  (EL j rs) (SND (EL j pqs)))))
    ⊆ set (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST (EL i rs) (SND (EL i pqs))))) -/
theorem sol_seq_FV_LR_TYPE_SUBST_LR_TYPE_SUBST_SND_j_SND_i :
    ∀ pqs rs dep i j s, monotone dep ∧ EVERY (UNCURRY dep) pqs ∧ sol_seq rs pqs ∧ i ≤ j ∧ j < LENGTH pqs →
      SUBSET (LIST_TO_SET (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST (EL j rs) (Prod.snd (EL j pqs))))))
        (LIST_TO_SET (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST (EL i rs) (Prod.snd (EL i pqs)))))) := by
  rintro ps rs dep i j s ⟨hm, hd, hs, hij, hj⟩
  exact FV_LR_TYPE_SUBST_mono _ _ s
    ⟨LR_TYPE_SUBST_type_preserving _ _ (sol_seq_is_const_or_type_SND rs ps j ⟨hs, hj⟩),
    LR_TYPE_SUBST_type_preserving _ _ (sol_seq_is_const_or_type_SND rs ps i ⟨hs, by omega⟩),
    sol_seq_FV_LR_TYPE_SUBST_SND_j_SND_i ps rs dep i j ⟨hm, hd, hs, hij, hj⟩⟩

/- HOL4: !pqs rs dep i j.
  monotone dep
  /\ EVERY (UNCURRY dep) pqs
  /\ sol_seq rs pqs
  /\ i <= j /\ j < LENGTH pqs
  ==>
    set(FV (LR_TYPE_SUBST (EL j rs) (SND (EL j pqs))))
    ⊆ set(FV (LR_TYPE_SUBST (EL i rs) (FST (EL i pqs)))) -/
theorem sol_seq_FV_LR_TYPE_SUBST_SND_j_FST_i :
    ∀ pqs rs dep i j, monotone dep ∧ EVERY (UNCURRY dep) pqs ∧ sol_seq rs pqs ∧ i ≤ j ∧ j < LENGTH pqs →
      SUBSET (LIST_TO_SET (FV (LR_TYPE_SUBST (EL j rs) (Prod.snd (EL j pqs)))))
        (LIST_TO_SET (FV (LR_TYPE_SUBST (EL i rs) (Prod.fst (EL i pqs))))) := by
  rintro ps rs dep i j ⟨hm, hd, hs, hij, hj⟩
  have h1 := sol_seq_FV_LR_TYPE_SUBST_SND_j_SND_i ps rs dep i j ⟨hm, hd, hs, hij, hj⟩
  have h2 := sol_seq_FV_LR_TYPE_SUBST_SND_FST ps rs dep i ⟨hm, hd, hs, by omega⟩
  exact fun v hv => h2 v (h1 v hv)

/- HOL4: !pqs rs dep i j s.
  monotone dep
  /\ EVERY (UNCURRY dep) pqs
  /\ sol_seq rs pqs
  /\ i <= j /\ j < LENGTH pqs
  ==>
    set (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST  (EL j rs) (SND (EL j pqs)))))
    ⊆ set (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST (EL i rs) (FST (EL i pqs))))) -/
theorem sol_seq_FV_LR_TYPE_SUBST_LR_TYPE_SUBST_SND_j_FST_i :
    ∀ pqs rs dep i j s, monotone dep ∧ EVERY (UNCURRY dep) pqs ∧ sol_seq rs pqs ∧ i ≤ j ∧ j < LENGTH pqs →
      SUBSET (LIST_TO_SET (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST (EL j rs) (Prod.snd (EL j pqs))))))
        (LIST_TO_SET (FV (LR_TYPE_SUBST s (LR_TYPE_SUBST (EL i rs) (Prod.fst (EL i pqs)))))) := by
  rintro ps rs dep i j s ⟨hm, hd, hs, hij, hj⟩
  exact FV_LR_TYPE_SUBST_mono _ _ s
    ⟨LR_TYPE_SUBST_type_preserving _ _ (sol_seq_is_const_or_type_SND rs ps j ⟨hs, hj⟩),
    LR_TYPE_SUBST_type_preserving _ _ (sol_seq_is_const_or_type_FST rs ps i ⟨hs, by omega⟩),
    sol_seq_FV_LR_TYPE_SUBST_SND_j_FST_i ps rs dep i j ⟨hm, hd, hs, hij, hj⟩⟩

/- HOL4: !e e' t t'.
  EVERY ((λx. MEM x (MAP Tyvar (tyvars t))) o SND) e
  /\ TYPE_SUBST e' t' = t
  /\ TYPE_SUBST (clean_tysubst e) t = t'
  ==> ALL_DISTINCT (MAP FST (clean_tysubst e)) -/
theorem bij_ALL_DISTINCT_FST :
    ∀ e e' t t', EVERY ((fun x => MEM x (MAP Tyvar (tyvars t))) ∘ Prod.snd) e ∧ TYPE_SUBST e' t' = t ∧
      TYPE_SUBST (clean_tysubst e) t = t' → ALL_DISTINCT (MAP Prod.fst (clean_tysubst e)) := by
  rintro e e' t t' ⟨hd, hb, hf⟩
  have hi : equal_ts_on ((clean_tysubst e).map (Prod.map (TYPE_SUBST e') id) ++ e') [] (tyvars t) :=
    (equal_ts_on_tyvars _ _ _).mpr (by rw [← TYPE_SUBST_compose, hf, hb, TYPE_SUBST_NIL])
  have hm : (clean_tysubst e).map Prod.fst =
      ((clean_tysubst e).map Prod.snd).map (TYPE_SUBST (clean_tysubst e)) := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨a, b⟩ hp
    obtain ⟨x, hx⟩ := (_root_.Aux.M15PartA.every_mem _ _).mp (clean_tysubst_SND_Tyvar e) (a,b) hp
    change b = Tyvar x at hx
    subst b
    exact (clean_tysubst_MEM a x e hp).symm
  rw [show MAP Prod.fst (clean_tysubst e) = (clean_tysubst e).map Prod.fst from rfl, hm]
  apply _root_.Aux.M15PartA.distinct_map_of_inj_on _ _ (clean_tysubst_ALL_DISTINCT_MAP_SND e)
  intro x hx y hy he
  have hx' : x ∈ MAP Tyvar (tyvars t) := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (_root_.Aux.M15PartA.every_mem _ _).mp hd p (clean_tysubst_SUBSET e p hp)
  have hy' : y ∈ MAP Tyvar (tyvars t) := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact (_root_.Aux.M15PartA.every_mem _ _).mp hd p (clean_tysubst_SUBSET e p hp)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx'
  obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hy'
  have hia := hi a ha
  have hib := hi b hb'
  simp only [← TYPE_SUBST_compose, TYPE_SUBST_NIL] at hia hib
  exact hia.symm.trans ((congrArg (TYPE_SUBST e') he).trans hib)

/- HOL4: !t' t e e'.
  TYPE_SUBST e t = t' /\ TYPE_SUBST e' t' = t
  ==>
    ALL_DISTINCT (MAP FST (FILTER ((λx. MEM x (MAP Tyvar (tyvars t))) o SND) (clean_tysubst e))) -/
theorem bij_props :
    ∀ t' t e e', TYPE_SUBST e t = t' ∧ TYPE_SUBST e' t' = t →
      ALL_DISTINCT (MAP Prod.fst (FILTER ((fun x => MEM x (MAP Tyvar (tyvars t))) ∘ Prod.snd)
            (clean_tysubst e))) := by
  rintro t' t e e' ⟨hf, hb⟩
  let P : type × type → Prop := (fun x => MEM x (MAP Tyvar (tyvars t))) ∘ Prod.snd
  have hd : EVERY P (FILTER P e) := (_root_.Aux.M15PartA.every_mem _ _).mpr
    (fun x hx => ((_root_.Aux.M15PartA.mem_filter _ _ _).mp hx).2)
  have hc : TYPE_SUBST (clean_tysubst (FILTER P e)) t = t' := by
    rw [← clean_tysubst_TYPE_SUBST_eq]
    exact (TYPE_SUBST_FILTER_SND_tyvars2' t e).symm.trans hf
  have h := bij_ALL_DISTINCT_FST (FILTER P e) e' t t' ⟨hd, hb, hc⟩
  simpa only [P, clean_tysubst_FILTER_SND] using h

/- HOL4: !t' t e e'.
  TYPE_SUBST e' t' = t /\ TYPE_SUBST e t = t'
  ==> !a. MEM a (tyvars t') ==> TYPE_SUBST e (TYPE_SUBST e' (Tyvar a)) = Tyvar a -/
theorem bij_props_inj1 :
    ∀ t' t e e', TYPE_SUBST e' t' = t ∧ TYPE_SUBST e t = t' → ∀ a, MEM a (tyvars t') →
      TYPE_SUBST e (TYPE_SUBST e' (Tyvar a)) = Tyvar a := by
  rintro t' t e e' ⟨h1, h2⟩ a ha
  have he : equal_ts_on (e'.map (Prod.map (TYPE_SUBST e) id) ++ e) [] (tyvars t') :=
    (equal_ts_on_tyvars _ _ _).mpr (by rw [← TYPE_SUBST_compose, h1, h2, TYPE_SUBST_NIL])
  simpa only [← TYPE_SUBST_compose, TYPE_SUBST_NIL] using he a ha

/- HOL4: !t' t e e'.
  TYPE_SUBST e' t' = t /\ TYPE_SUBST e t = t'
  ==> !a. MEM a (tyvars t') ==> ?b. TYPE_SUBST e' (Tyvar a) = Tyvar b -/
theorem bij_props_all_Tyvar :
    ∀ t' t e e', TYPE_SUBST e' t' = t ∧ TYPE_SUBST e t = t' → ∀ a, MEM a (tyvars t') →
      ∃ b, TYPE_SUBST e' (Tyvar a) = Tyvar b := by
  intro t' t e e' h a ha
  have he := bij_props_inj1 t' t e e' h a ha
  cases ht : TYPE_SUBST e' (Tyvar a) with
  | Tyvar b => exact ⟨b, rfl⟩
  | Tyapp c ts => simp [ht, TYPE_SUBST] at he

/- HOL4: !t' t e e'.
  TYPE_SUBST e' t' = t /\ TYPE_SUBST e t = t'
  ==> !a b. MEM a (tyvars t') /\ MEM b (tyvars t') /\
    TYPE_SUBST e' (Tyvar a) = TYPE_SUBST e' (Tyvar b)
    ==> a = b -/
theorem bij_props_inj :
    ∀ t' t e e', TYPE_SUBST e' t' = t ∧ TYPE_SUBST e t = t' →
      ∀ a b, MEM a (tyvars t') ∧ MEM b (tyvars t') ∧ TYPE_SUBST e' (Tyvar a) = TYPE_SUBST e' (Tyvar b) → a = b := by
  rintro t' t e e' h a b ⟨ha, hb, he⟩
  have h1 := bij_props_inj1 t' t e e' h a ha
  have h2 := bij_props_inj1 t' t e e' h b hb
  rw [he, h2] at h1
  exact type.Tyvar.inj h1.symm

/- HOL4: !t t' e e'. TYPE_SUBST e t = t' /\ TYPE_SUBST e' t' = t
  /\ EVERY ((λx. MEM x (MAP Tyvar (tyvars t))) o SND) e
  /\ ALL_DISTINCT (MAP SND e)
  ==> EVERY ((λx. MEM x (MAP Tyvar (tyvars t'))) o FST) e -/
theorem bij_props_restr_tyvars :
    ∀ t t' e e', TYPE_SUBST e t = t' ∧ TYPE_SUBST e' t' = t ∧
      EVERY ((fun x => MEM x (MAP Tyvar (tyvars t))) ∘ Prod.snd) e ∧ ALL_DISTINCT (MAP Prod.snd e) →
      EVERY ((fun x => MEM x (MAP Tyvar (tyvars t'))) ∘ Prod.fst) e := by
  rintro t t' e e' ⟨hf, hb, hd, hn⟩
  apply (_root_.Aux.M15PartA.every_mem _ _).mpr
  rintro ⟨a, b⟩ hp
  obtain ⟨x, hx, hxb⟩ := List.mem_map.mp
    ((_root_.Aux.M15PartA.every_mem _ _).mp hd (a,b) hp)
  change Tyvar x = b at hxb
  subst b
  have he : TYPE_SUBST e (Tyvar x) = a := TYPE_SUBST_MEM' e x a ⟨hn, hp⟩
  obtain ⟨y, hy⟩ := bij_props_all_Tyvar t t' e' e ⟨hf, hb⟩ x hx
  have hay : a = Tyvar y := he.symm.trans hy
  apply List.mem_map.mpr
  refine ⟨y, ?_, hay.symm⟩
  rw [← hf]
  apply Eq.mpr (congrFun (tyvars_TYPE_SUBST t e) y)
  refine ⟨x, hx, ?_⟩
  have hy' : holSyntaxLib.REV_ASSOCD (Tyvar x) e (Tyvar x) = Tyvar y := by
    simpa only [TYPE_SUBST] using hy
  rw [hy']
  simp [tyvars]

/- HOL4: !t t' e e'. TYPE_SUBST e t = t' /\ TYPE_SUBST e' t' = t
  ==> ?s. TYPE_SUBST s t = t' /\ ALL_DISTINCT (MAP SND s)
  /\ ALL_DISTINCT (MAP FST s)
  /\ EVERY (UNCURRY $<>) s
  /\ EVERY ((λx. MEM x (MAP Tyvar (tyvars t))) o SND) s
  /\ EVERY ((λx. MEM x (MAP Tyvar (tyvars t'))) o FST) s
  /\ EVERY (λx. ?a b. x = (Tyvar a,Tyvar b)) s -/
theorem bij_props_wlog :
    ∀ t t' e e', TYPE_SUBST e t = t' ∧ TYPE_SUBST e' t' = t →
      ∃ s, TYPE_SUBST s t = t' ∧ ALL_DISTINCT (MAP Prod.snd s) ∧ ALL_DISTINCT (MAP Prod.fst s) ∧
      EVERY (fun (x, y) => x ≠ y) s ∧ EVERY ((fun x => MEM x (MAP Tyvar (tyvars t))) ∘ Prod.snd) s ∧
      EVERY ((fun x => MEM x (MAP Tyvar (tyvars t'))) ∘ Prod.fst) s ∧
      EVERY (fun x => ∃ a b, x = (Tyvar a, Tyvar b)) s := by
  rintro t t' e e' ⟨hf, hb⟩
  let P : type × type → Prop := (fun x => MEM x (MAP Tyvar (tyvars t))) ∘ Prod.snd
  let s := FILTER P (clean_tysubst e)
  have hs : TYPE_SUBST s t = t' :=
    (TYPE_SUBST_FILTER_SND_tyvars2' t (clean_tysubst e)).symm.trans
      ((clean_tysubst_TYPE_SUBST_eq t e).symm.trans hf)
  have hn : ALL_DISTINCT (MAP Prod.snd s) :=
    _root_.Aux.M15PartA.distinct_map_filter Prod.snd P _ (clean_tysubst_ALL_DISTINCT_MAP_SND e)
  have hd : EVERY P s := (_root_.Aux.M15PartA.every_mem _ _).mpr
    (fun x hx => ((_root_.Aux.M15PartA.mem_filter _ _ _).mp hx).2)
  have ht := bij_props_restr_tyvars t t' s e' ⟨hs, hb, hd, hn⟩
  refine ⟨s, hs, hn, bij_props t' t e e' ⟨hf, hb⟩, ?_, hd, ht, ?_⟩
  · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    intro x hx
    exact (_root_.Aux.M15PartA.every_mem _ _).mp (clean_tysubst_ineq e) x
      (((_root_.Aux.M15PartA.mem_filter _ _ _).mp hx).1)
  · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    rintro ⟨a,b⟩ hx
    obtain ⟨x, _, he⟩ := List.mem_map.mp ((_root_.Aux.M15PartA.every_mem _ _).mp ht (a,b) hx)
    obtain ⟨y, _, he'⟩ := List.mem_map.mp ((_root_.Aux.M15PartA.every_mem _ _).mp hd (a,b) hx)
    exact ⟨x, y, Prod.ext he.symm he'.symm⟩

/- HOL4: !e e' t t'. TYPE_SUBST e t = t' /\ TYPE_SUBST e' t' = t
  ==> ?s. var_renaming s /\ TYPE_SUBST s t = TYPE_SUBST e t -/
theorem bij_props_var_renaming :
    ∀ e e' t t', TYPE_SUBST e t = t' ∧ TYPE_SUBST e' t' = t →
      ∃ s, var_renaming s ∧ TYPE_SUBST s t = TYPE_SUBST e t := by
  rintro e e' t u ⟨hf,hb⟩
  obtain ⟨s,hs,hd,hi,hne,hdom,hrange,hvars⟩ := bij_props_wlog t u e e' ⟨hf,hb⟩
  obtain ⟨_,hd',hne',hset,ext,happ,_,hext⟩ := ALOOKUP_bij_prop s ⟨hi,hd,hne⟩
  rw [happ] at hd' hne' hset
  have hv : EVERY (fun p => ∃ a, p.2 = Tyvar a) (s ++ ext) := by
    apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a,b,rfl⟩ := (_root_.Aux.M15PartA.every_mem _ _).mp hvars p hp
      exact ⟨b,rfl⟩
    · obtain ⟨q,hq,hqp⟩ := List.mem_map.mp
        (hext p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩))
      obtain ⟨a,b,hq'⟩ := (_root_.Aux.M15PartA.every_mem _ _).mp hvars q hq
      exact ⟨a,hqp.symm.trans (congrArg Prod.fst hq')⟩
  refine ⟨s ++ ext,⟨⟨hset,hne',hd'⟩,hv⟩,?_⟩
  apply Eq.trans ?_ (hs.trans hf.symm)
  apply (equal_ts_on_tyvars _ _ t).mp
  intro x hx
  by_cases hm : Tyvar x ∈ s.map Prod.snd
  · exact TYPE_SUBST_drop_suffix s x hm ext
  · have hfx : Tyvar x ∉ s.map Prod.fst := by
      intro hfx
      obtain ⟨p,hp,hpx⟩ := List.mem_map.mp hfx
      obtain ⟨a,b,hp'⟩ := (_root_.Aux.M15PartA.every_mem _ _).mp hvars p hp
      subst p
      have hab : a = x := type.Tyvar.inj hpx
      subst a
      have hxb := (_root_.Aux.M15PartA.every_mem _ _).mp hdom (Tyvar x,Tyvar b) hp
      obtain ⟨b',hb',heq⟩ := List.mem_map.mp hxb
      have hbb : b' = b := type.Tyvar.inj heq
      subst b'
      have hbmem : b ∈ tyvars t := hb'
      have hsb := TYPE_SUBST_MEM' s b (Tyvar x) ⟨hd,hp⟩
      have hsx : TYPE_SUBST s (Tyvar x) = Tyvar x := by
        simpa only [TYPE_SUBST] using REV_ASSOCD_NOT_MEM_drop s (Tyvar x) hm
      have hbx := bij_props_inj t u e' s ⟨hs,hb⟩ b x ⟨hbmem,hx,hsb.trans hsx.symm⟩
      subst b
      exact hm (List.mem_map.mpr ⟨_,hp,rfl⟩)
    have hmext : Tyvar x ∉ ext.map Prod.snd := fun h => hfx (hext _ h)
    simpa only [TYPE_SUBST] using (REV_ASSOCD_NOT_MEM_drop (s ++ ext) (Tyvar x)
      (by simpa only [MAP,List.map_append,List.mem_append,not_or] using And.intro hm hmext)).trans
        (REV_ASSOCD_NOT_MEM_drop s (Tyvar x) hm).symm

/- HOL4: !e e' t t'. TYPE_SUBST e t = t' /\ TYPE_SUBST e' t' = t
  ==> equiv_ts_on e [] (tyvars t) -/
theorem bij_props_equiv_ts_on :
    ∀ e e' t t', TYPE_SUBST e t = t' ∧ TYPE_SUBST e' t' = t → equiv_ts_on e [] (tyvars t) := by
  intro e e' t t' h
  obtain ⟨s, hs, he⟩ := bij_props_var_renaming e e' t t' h
  exact (equiv_ts_on_tyvars e [] t).mpr ⟨s, hs, by simpa [TYPE_SUBST_NIL] using he.symm⟩

/- HOL4: !e t t'. TYPE_SUBST e t = t' /\ (!e'. TYPE_SUBST e' t' <> t)
  ==>
  ((?a m l. MEM a (tyvars t) /\ MEM (Tyvar a) (MAP SND e) /\ TYPE_SUBST e (Tyvar a) = Tyapp m l)
  \/ (?a b. a <> b /\ MEM a (tyvars t) /\ MEM b (tyvars t)
    /\ TYPE_SUBST e (Tyvar a) = TYPE_SUBST e (Tyvar b))) -/
theorem is_instance_NOT_is_instance_imp :
    ∀ e t t', TYPE_SUBST e t = t' ∧ (∀ e', TYPE_SUBST e' t' ≠ t) →
      (∃ a m l, MEM a (tyvars t) ∧ MEM (Tyvar a) (MAP Prod.snd e) ∧ TYPE_SUBST e (Tyvar a) = Tyapp m l) ∨
      ∃ a b, a ≠ b ∧ MEM a (tyvars t) ∧ MEM b (tyvars t) ∧ TYPE_SUBST e (Tyvar a) = TYPE_SUBST e (Tyvar b) := by
  rintro e t t' ⟨hf, hn⟩
  apply Classical.byContradiction
  intro h
  have hv : ∀ x, MEM x (tyvars t) → ∃ y, TYPE_SUBST e (Tyvar x) = Tyvar y := by
    intro x hx
    cases he : TYPE_SUBST e (Tyvar x) with
    | Tyvar y => exact ⟨y, rfl⟩
    | Tyapp m l =>
      apply False.elim
      apply h
      refine Or.inl ⟨x, m, l, hx, ?_, he⟩
      apply Classical.byContradiction
      intro hm
      have hid := REV_ASSOCD_NOT_MEM_drop e (Tyvar x) hm
      have hh : TYPE_SUBST e (Tyvar x) = Tyvar x := by simpa only [TYPE_SUBST] using hid
      rw [he] at hh
      contradiction
  have hi : ∀ x y, MEM x (tyvars t) ∧ MEM y (tyvars t) ∧
      TYPE_SUBST e (Tyvar x) = TYPE_SUBST e (Tyvar y) → x = y := by
    rintro x y ⟨hx, hy, he⟩
    apply Classical.byContradiction
    intro hne
    exact h (Or.inr ⟨x, y, hne, hx, hy, he⟩)
  let u := MAP (fun x => (Tyvar x, TYPE_SUBST (clean_tysubst e) (Tyvar x))) (nub (tyvars t))
  apply hn u
  rw [← hf, TYPE_SUBST_compose]
  apply Eq.trans ((equal_ts_on_tyvars _ [] t).mp ?_) (TYPE_SUBST_NIL t)
  intro x hx
  rw [← TYPE_SUBST_compose, TYPE_SUBST_NIL]
  exact _root_.Aux.M15PartA.inverse_on_vars e (tyvars t) x ⟨⟨hv, hi⟩, hx⟩

/- HOL4: !t s. invertible_on s (tyvars t) <=> ?s'. TYPE_SUBST s' (TYPE_SUBST s t) = t -/
theorem invertible_on_tyvars :
    ∀ t s, invertible_on s (tyvars t) ↔ ∃ s', TYPE_SUBST s' (TYPE_SUBST s t) = t := by
  intro t s
  have he (s' : Subst) : (∀ x ∈ tyvars t, TYPE_SUBST s' (TYPE_SUBST s (Tyvar x)) = Tyvar x) ↔
      TYPE_SUBST s' (TYPE_SUBST s t) = t := by
    simpa [equal_ts_on, ← TYPE_SUBST_compose, TYPE_SUBST_NIL] using
      (equal_ts_on_tyvars (s.map (Prod.map (TYPE_SUBST s') id) ++ s') [] t)
  exact exists_congr he

/- HOL4: !t s. is_const_or_type t ==>
    (invertible_on s (FV t) <=> ?s'. LR_TYPE_SUBST s' (LR_TYPE_SUBST s t) = t) -/
theorem invertible_on_FV :
    ∀ t s, is_const_or_type t → (invertible_on s (FV t) ↔ ∃ s', LR_TYPE_SUBST s' (LR_TYPE_SUBST s t) = t) := by
  intro t s ht
  have he (s' : Subst) : (∀ x ∈ FV t, TYPE_SUBST s' (TYPE_SUBST s (Tyvar x)) = Tyvar x) ↔
      LR_TYPE_SUBST s' (LR_TYPE_SUBST s t) = t := by
    simpa [equal_ts_on, ← TYPE_SUBST_compose, LR_TYPE_SUBST_NIL t ht, TYPE_SUBST_NIL,
      ← LR_TYPE_SUBST_compose _ _ _ ht] using
      (equal_ts_on_FV (s.map (Prod.map (TYPE_SUBST s') id) ++ s') [] t ht)
  exact exists_congr he

/- HOL4: !s vars. invertible_on s vars
  <=> invertible_on s (tyvars (Tyapp x (MAP Tyvar $ nub vars))) -/
theorem invertible_on_tyvars_Tyapp (x : mlstring) :
    ∀ s vars, invertible_on s vars ↔ invertible_on s (tyvars (Tyapp x (MAP Tyvar (nub vars)))) := by
  intro s vars
  have hm : ∀ a, MEM a (tyvars (Tyapp x (MAP Tyvar (nub vars)))) ↔ MEM a vars := by
    intro a
    simp only [MEM, overloading_holSyntaxExtra.Aux.mem_app, MAP, List.mem_map]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, ha⟩
      simp only [tyvars, List.mem_singleton] at ha
      subst b
      exact (_root_.Aux.M15PartA.nub_mem vars a).mp hb
    · intro ha
      exact ⟨Tyvar a, ⟨a, (_root_.Aux.M15PartA.nub_mem vars a).mpr ha, rfl⟩, by simp [tyvars]⟩
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, fun a ha => hr a ((hm a).mp ha)⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, fun a ha => hr a ((hm a).mpr ha)⟩

/- HOL4: !s vars. invertible_on s vars ==>
    ((!x. MEM x vars ==> ?y. TYPE_SUBST s (Tyvar x) = Tyvar y)
    /\ !x y. MEM x vars /\ MEM y vars
      /\ TYPE_SUBST s (Tyvar x) = TYPE_SUBST s (Tyvar y)
      ==> x = y) -/
theorem invertible_on_imp1 :
    ∀ s vars, invertible_on s vars → (∀ x, MEM x vars → ∃ y, TYPE_SUBST s (Tyvar x) = Tyvar y) ∧
      ∀ x y, MEM x vars ∧ MEM y vars ∧ TYPE_SUBST s (Tyvar x) = TYPE_SUBST s (Tyvar y) → x = y := by
  rintro s vars ⟨r, hr⟩
  constructor
  · intro x hx
    have hh := hr x hx
    cases he : TYPE_SUBST s (Tyvar x) with
    | Tyvar y => exact ⟨y, rfl⟩
    | Tyapp n ts => rw [he, TYPE_SUBST] at hh; contradiction
  · rintro x y ⟨hx, hy, he⟩
    have hh := congrArg (TYPE_SUBST r) he
    rw [hr x hx, hr y hy] at hh
    exact type.Tyvar.inj hh

/- HOL4: !s vars x. ((!x. MEM x vars ==> ?y. TYPE_SUBST s (Tyvar x) = Tyvar y)
      /\ !x y. MEM x vars /\ MEM y vars
        /\ TYPE_SUBST s (Tyvar x) = TYPE_SUBST s (Tyvar y)
        ==> x = y)
      /\ MEM x vars ==>
    TYPE_SUBST (MAP (λx. (Tyvar x, TYPE_SUBST (clean_tysubst s) (Tyvar x))) $ nub vars)
      (TYPE_SUBST s (Tyvar x)) = Tyvar x -/
theorem invertible_on_imp2 :
    ∀ s vars x, ((∀ x, MEM x vars → ∃ y, TYPE_SUBST s (Tyvar x) = Tyvar y) ∧ ∀ x y, MEM x vars ∧ MEM y vars ∧
        TYPE_SUBST s (Tyvar x) = TYPE_SUBST s (Tyvar y) → x = y) ∧ MEM x vars →
    TYPE_SUBST (MAP (fun x => (Tyvar x, TYPE_SUBST (clean_tysubst s) (Tyvar x))) (nub vars))
        (TYPE_SUBST s (Tyvar x)) = Tyvar x := by
  exact _root_.Aux.M15PartA.inverse_on_vars

/- HOL4: !s vars. invertible_on s vars
    <=> ((!x. MEM x vars ==> ?y. TYPE_SUBST s (Tyvar x) = Tyvar y)
    /\ !x y. MEM x vars /\ MEM y vars
      /\ TYPE_SUBST s (Tyvar x) = TYPE_SUBST s (Tyvar y)
      ==> x = y) -/
theorem invertible_on_eq' :
    ∀ s vars, invertible_on s vars ↔ (∀ x, MEM x vars → ∃ y, TYPE_SUBST s (Tyvar x) = Tyvar y) ∧
      ∀ x y, MEM x vars ∧ MEM y vars ∧ TYPE_SUBST s (Tyvar x) = TYPE_SUBST s (Tyvar y) → x = y := by
  intro s vars
  exact ⟨invertible_on_imp1 s vars, fun h => ⟨_, fun x hx => invertible_on_imp2 s vars x ⟨h, hx⟩⟩⟩

/- HOL4: !ty chr. invertible_on (SND $ normalise_tyvars_rec ty chr) (tyvars ty) -/
theorem invertible_on_normalise_tyvars_rec :
    ∀ ty chr, invertible_on (Prod.snd (normalise_tyvars_rec ty chr)) (tyvars ty) := by
  intro ty chr
  obtain ⟨f, hf⟩ := renaming_undo_eq (normalise_tyvars_rec ty chr).2 ty
    ⟨non_triv_normalise_tyvars_rec ty chr, normalise_tyvars_rec_disj_dom_img ty chr,
      normalise_tyvars_rec_distinct_fst ty chr, normalise_tyvars_rec_subst_dist_fst ty chr⟩
  exact (invertible_on_tyvars ty _).mpr ⟨f [], by simpa only [TYPE_SUBST_NIL] using hf []⟩

/- HOL4: !s vars. ((!x. MEM x vars ==> ?y. TYPE_SUBST s (Tyvar x) = Tyvar y)
      /\ !x y. MEM x vars /\ MEM y vars
        /\ TYPE_SUBST s (Tyvar x) = TYPE_SUBST s (Tyvar y)
        ==> x = y)
        <=> !x. MEM x vars ==>
    TYPE_SUBST (MAP (λx. (Tyvar x, TYPE_SUBST (clean_tysubst s) (Tyvar x))) $ nub vars)
      (TYPE_SUBST s (Tyvar x)) = Tyvar x -/
theorem invertible_on_eq :
    ∀ s vars, (∀ x, MEM x vars → ∃ y, TYPE_SUBST s (Tyvar x) = Tyvar y) ∧ (∀ x y, MEM x vars ∧ MEM y vars ∧
        TYPE_SUBST s (Tyvar x) = TYPE_SUBST s (Tyvar y) → x = y) ↔ ∀ x, MEM x vars →
    TYPE_SUBST (MAP (fun x => (Tyvar x, TYPE_SUBST (clean_tysubst s) (Tyvar x))) (nub vars))
        (TYPE_SUBST s (Tyvar x)) = Tyvar x := by
  intro s vars
  constructor
  · intro h x hx
    exact invertible_on_imp2 s vars x ⟨h, hx⟩
  · intro h
    exact invertible_on_imp1 s vars ⟨_, h⟩

/- HOL4: !s ty. invertible_on s (tyvars ty) <=>
      TYPE_SUBST (MAP (λx. (Tyvar x, TYPE_SUBST (clean_tysubst s) (Tyvar x))) $ tyvars ty)
      (TYPE_SUBST s ty) = ty -/
theorem invertible_on_tyvars' :
    ∀ s ty, invertible_on s (tyvars ty) ↔
      TYPE_SUBST (MAP (fun x => (Tyvar x, TYPE_SUBST (clean_tysubst s) (Tyvar x))) (tyvars ty))
        (TYPE_SUBST s ty) = ty := by
  intro s ty
  constructor
  · intro h
    rw [TYPE_SUBST_compose]
    apply Eq.trans ((equal_ts_on_tyvars _ [] ty).mp ?_) (TYPE_SUBST_NIL ty)
    intro a ha
    rw [← TYPE_SUBST_compose, TYPE_SUBST_NIL]
    have hh := invertible_on_imp2 s (tyvars ty) a ⟨invertible_on_imp1 s _ h, ha⟩
    rwa [_root_.Aux.M15PartA.nub_distinct _ (tyvars_ALL_DISTINCT ty)] at hh
  · intro h
    exact (invertible_on_tyvars ty s).mpr ⟨_, h⟩

/- HOL4: !s vars. invertible_on s vars <=>
  let s' = inverse_on s vars
  in (
    EVERY (λx. case x of (Tyvar a, Tyvar b) => T | _ => F) s'
    /\ ALL_DISTINCT (MAP FST s')
    /\ EVERY (λx. if (MEM x $ MAP FST s') then (MEM x $ MAP SND s') else T) (MAP Tyvar vars)) -/
theorem invertible_on_compute :
    ∀ s vars, invertible_on s vars ↔
      let s' := inverse_on s vars
      EVERY (fun x => match x with
        | (Tyvar _, Tyvar _) => True
        | _ => False) s' ∧
      ALL_DISTINCT (MAP Prod.fst s') ∧
      EVERY (fun x => if MEM x (MAP Prod.fst s') then MEM x (MAP Prod.snd s') else True)
        (MAP Tyvar vars) := by
  intro s vars
  let r := inverse_on s vars
  have hm (p : type × type) : p ∈ r ↔ p ∈ clean_tysubst s ∧ p.2 ∈ vars.map Tyvar :=
    _root_.Aux.M15PartA.mem_filter _ _ p
  have hd : ALL_DISTINCT (MAP Prod.snd r) :=
    _root_.Aux.M15PartA.distinct_map_filter Prod.snd _ _ (clean_tysubst_ALL_DISTINCT_MAP_SND s)
  have he (x : mlstring) (hx : x ∈ vars) : TYPE_SUBST s (Tyvar x) = TYPE_SUBST r (Tyvar x) := by
    rw [clean_tysubst_TYPE_SUBST_eq]
    simpa only [TYPE_SUBST, r, inverse_on, MAP, MEM, List.mem_map, type.Tyvar.injEq,
      exists_eq_right, hx, ↓reduceIte] using
      (holSyntaxLib.REV_ASSOCD_FILTER (fun y => y ∈ vars.map Tyvar) (clean_tysubst s) (Tyvar x) (Tyvar x) ()).symm
  have hp (u : type) (x : mlstring) (h : (u, Tyvar x) ∈ r) : TYPE_SUBST s (Tyvar x) = u :=
    (clean_tysubst_TYPE_SUBST_eq (Tyvar x) s).trans (clean_tysubst_MEM u x s ((hm _).mp h).1)
  have hv (p : type × type) (h : p ∈ r) : ∃ x, p.2 = Tyvar x ∧ x ∈ vars := by
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp ((hm p).mp h).2
    exact ⟨x, heq.symm, hx⟩
  constructor
  · intro hinv
    obtain ⟨hall, hinj⟩ := invertible_on_imp1 s vars hinv
    refine ⟨?_, ?_, ?_⟩
    · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
      rintro ⟨u, v⟩ h
      obtain ⟨x, rfl, hx⟩ := hv (u, v) h
      obtain ⟨y, hy⟩ := hall x hx
      have hu : u = Tyvar y := (hp u x h).symm.trans hy
      simp [hu]
    · have heq : MAP Prod.fst r = (MAP Prod.snd r).map (TYPE_SUBST s) := by
        simp only [MAP, List.map_map]
        apply List.map_congr_left
        intro p h
        obtain ⟨x, hx, _⟩ := hv p h
        rcases p with ⟨u, v⟩
        change v = Tyvar x at hx
        subst v
        exact (hp u x h).symm
      rw [heq]
      apply _root_.Aux.M15PartA.distinct_map_of_inj_on _ _ hd
      intro u hu v hv' huv
      obtain ⟨p, hpr, rfl⟩ := List.mem_map.mp hu
      obtain ⟨q, hqr, rfl⟩ := List.mem_map.mp hv'
      obtain ⟨x, hx, hxm⟩ := hv p hpr
      obtain ⟨y, hy, hym⟩ := hv q hqr
      rw [hx, hy] at huv ⊢
      exact congrArg Tyvar (hinj x y ⟨hxm, hym, huv⟩)
    · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
      intro u hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      split
      next hfirst =>
        apply Classical.byContradiction
        intro hlast
        obtain ⟨p, hpr, hpx⟩ := List.mem_map.mp hfirst
        obtain ⟨y, hpy, hym⟩ := hv p hpr
        have hid : TYPE_SUBST s (Tyvar x) = Tyvar x :=
          (he x hx).trans (by simpa only [TYPE_SUBST] using REV_ASSOCD_NOT_MEM_drop r (Tyvar x) hlast)
        have hpair : (Tyvar x, Tyvar y) ∈ r := by simpa only [← hpx, ← hpy] using hpr
        have hyx : y = x := hinj y x ⟨hym, hx, (hp _ _ hpair).trans hid.symm⟩
        apply hlast
        exact List.mem_map.mpr ⟨p, hpr, hpy.trans (congrArg Tyvar hyx)⟩
      next => trivial
  · rintro ⟨hall, hfirst, hclosed⟩
    refine ⟨MAP SWAP r, ?_⟩
    intro x hx
    rw [he x hx]
    have hswap : ALL_DISTINCT (MAP Prod.snd (MAP SWAP r)) := by
      simpa [MAP, List.map_map, SWAP, Function.comp_def] using hfirst
    by_cases hdom : MEM (Tyvar x) (MAP Prod.snd r)
    · obtain ⟨u, hu, hpair⟩ := TYPE_SUBST_MEM_MAP_SND r x hdom
      rw [hu]
      have htypes := (_root_.Aux.M15PartA.every_mem _ _).mp hall (u, Tyvar x) hpair
      cases u with
      | Tyapp c ts => contradiction
      | Tyvar y =>
        exact TYPE_SUBST_MEM' _ y (Tyvar x) ⟨hswap, List.mem_map.mpr ⟨(Tyvar y, Tyvar x), hpair, rfl⟩⟩
    · have hid : TYPE_SUBST r (Tyvar x) = Tyvar x := by
        simpa only [TYPE_SUBST] using REV_ASSOCD_NOT_MEM_drop r (Tyvar x) hdom
      rw [hid]
      have hnot : ¬ MEM (Tyvar x) (MAP Prod.fst r) := by
        intro hm'
        have hc := (_root_.Aux.M15PartA.every_mem _ _).mp hclosed (Tyvar x) (List.mem_map_of_mem hx)
        change (if MEM (Tyvar x) (MAP Prod.fst r) then MEM (Tyvar x) (MAP Prod.snd r) else True) at hc
        simp only [hm', ↓reduceIte] at hc
        exact hdom hc
      simpa only [TYPE_SUBST, MAP, List.map_map, SWAP, Function.comp_def] using
        REV_ASSOCD_NOT_MEM_drop (MAP SWAP r) (Tyvar x)
          (by simpa [MAP, List.map_map, SWAP, Function.comp_def] using hnot)

/- HOL4: !s ty. invertible_on s (tyvars ty) = equiv_ts_on s [] (tyvars ty) -/
theorem invertible_on_equiv_ts_on :
    ∀ s ty, invertible_on s (tyvars ty) ↔ equiv_ts_on s [] (tyvars ty) := by
  intro s ty
  constructor
  · intro h
    obtain ⟨r, hr⟩ := (invertible_on_tyvars ty s).mp h
    exact bij_props_equiv_ts_on s r ty (TYPE_SUBST s ty) ⟨rfl, hr⟩
  · intro h
    obtain ⟨e, he, hh⟩ := (equiv_ts_on_tyvars _ _ _).mp h
    rw [TYPE_SUBST_NIL] at hh
    apply (invertible_on_tyvars ty s).mpr
    exact ⟨MAP SWAP e, by rw [hh, var_renaming_SWAP_id e ty he]⟩

/- HOL4: !s p. is_const_or_type p ==> invertible_on s (FV p) = equiv_ts_on s [] (FV p) -/
theorem invertible_on_equiv_ts_on_FV :
    ∀ s p, is_const_or_type p → (invertible_on s (FV p) ↔ equiv_ts_on s [] (FV p)) := by
  intro s p hp
  cases p with
  | inl t => exact invertible_on_equiv_ts_on s t
  | inr t => cases t <;> simp_all only [is_const_or_type]; exact invertible_on_equiv_ts_on s _

/- HOL4: !r s vars. invertible_on (MAP (TYPE_SUBST s ## I) r ++ s) vars
  <=> invertible_on r vars
  /\ invertible_on s (FLAT (MAP tyvars (MAP (λx. TYPE_SUBST r $ Tyvar x) vars))) -/
theorem invertible_on_composition :
    ∀ r s vars, invertible_on (MAP (PAIR_MAP (TYPE_SUBST s) I) r ++ s) vars ↔
      invertible_on r vars ∧ invertible_on s (FLAT (MAP tyvars (MAP (fun x => TYPE_SUBST r (Tyvar x)) vars))) := by
  intro r s vars
  change invertible_on (r.map (Prod.map (TYPE_SUBST s) id) ++ s) vars ↔ _
  constructor
  · rintro ⟨u, hu⟩
    have hr : invertible_on r vars := ⟨s.map (Prod.map (TYPE_SUBST u) id) ++ u, by
      intro x hx
      rw [← TYPE_SUBST_compose]
      simpa only [← TYPE_SUBST_compose] using hu x hx⟩
    refine ⟨hr, (invertible_on_eq' _ _).mpr ⟨?_, ?_⟩⟩
    · intro y hy
      simp only [MEM, _root_.Aux.M15PartA.mem_flat, MAP, List.mem_map] at hy
      obtain ⟨ys, ⟨t, ⟨x, hx, rfl⟩, rfl⟩, hy⟩ := hy
      obtain ⟨a, ha⟩ := (invertible_on_imp1 r vars hr).1 x hx
      have hey : y = a := by simpa [ha, tyvars] using hy
      subst y
      have he := hu x hx
      rw [← TYPE_SUBST_compose, ha] at he
      cases hy' : TYPE_SUBST s (Tyvar a) with
      | Tyvar b => exact ⟨b, rfl⟩
      | Tyapp n ts => simp [hy', TYPE_SUBST] at he
    · rintro y z ⟨hy, hz, he⟩
      simp only [MEM, _root_.Aux.M15PartA.mem_flat, MAP, List.mem_map] at hy hz
      obtain ⟨ys, ⟨t, ⟨x, hx, rfl⟩, rfl⟩, hy⟩ := hy
      obtain ⟨zs, ⟨t, ⟨w, hw, rfl⟩, rfl⟩, hz⟩ := hz
      obtain ⟨a, ha⟩ := (invertible_on_imp1 r vars hr).1 x hx
      obtain ⟨b, hb⟩ := (invertible_on_imp1 r vars hr).1 w hw
      have hey : y = a := by simpa [ha, tyvars] using hy
      have hez : z = b := by simpa [hb, tyvars] using hz
      subst y
      subst z
      have h1 := hu x hx
      have h2 := hu w hw
      rw [← TYPE_SUBST_compose, ha, he] at h1
      rw [← TYPE_SUBST_compose, hb] at h2
      have hxw : x = w := type.Tyvar.inj (h1.symm.trans h2)
      exact type.Tyvar.inj (ha.symm.trans ((congrArg (fun x => TYPE_SUBST r (Tyvar x)) hxw).trans hb))
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨v.map (Prod.map (TYPE_SUBST u) id) ++ u, ?_⟩
    intro x hx
    rw [← TYPE_SUBST_compose, ← TYPE_SUBST_compose]
    have he : TYPE_SUBST v (TYPE_SUBST s (TYPE_SUBST r (Tyvar x))) = TYPE_SUBST r (Tyvar x) := by
      rw [TYPE_SUBST_compose]
      apply Eq.trans ((equal_ts_on_tyvars _ [] _).mp ?_) (TYPE_SUBST_NIL _)
      intro y hy
      rw [← TYPE_SUBST_compose, TYPE_SUBST_NIL]
      apply hv y
      simp only [MEM, _root_.Aux.M15PartA.mem_flat, MAP, List.mem_map]
      exact ⟨tyvars (TYPE_SUBST r (Tyvar x)), ⟨TYPE_SUBST r (Tyvar x), ⟨x, hx, rfl⟩, rfl⟩, hy⟩
    rw [he]
    exact hu x hx

/- HOL4: !s r vars. equiv_ts_on s r vars
  ==> invertible_on s vars = invertible_on r vars -/
theorem equiv_ts_on_invertible_on_eq :
    ∀ s r vars, equiv_ts_on s r vars → (invertible_on s vars ↔ invertible_on r vars) := by
  have aux : ∀ s r vars, equiv_ts_on s r vars → invertible_on s vars → invertible_on r vars := by
    rintro s r vars ⟨e, he, hh⟩ ⟨t, ht⟩
    refine ⟨e.map (Prod.map (TYPE_SUBST t) id) ++ t, ?_⟩
    intro a ha
    have h := hh a ha
    rw [← TYPE_SUBST_compose] at h ⊢
    rw [← h]
    exact ht a ha
  intro s r vars h
  exact ⟨aux s r vars h, aux r s vars ((equiv_ts_on_symm _ _ _).mp h)⟩

/- HOL4: !s t. (!a. MEM a (tyvars t) ==> ?b. TYPE_SUBST s (Tyvar a) = Tyvar b)
  ==> CARD (set (tyvars (TYPE_SUBST s t))) <= CARD (set (tyvars t)) -/
theorem renaming_CARD_LESS_OR_EQ :
    ∀ s t, (∀ a, MEM a (tyvars t) → ∃ b, TYPE_SUBST s (Tyvar a) = Tyvar b) →
      CARD (LIST_TO_SET (tyvars (TYPE_SUBST s t))) ≤ CARD (LIST_TO_SET (tyvars t)) := by
  intro s t h
  apply _root_.Aux.M15PartA.card_tyvars_subst s t
  intro a ha
  obtain ⟨b,hb⟩ := h a ha
  simp [hb,tyvars]

/- HOL4: !t. (∀a m l.
            MEM a (tyvars t) ∧ MEM (Tyvar a) (MAP SND i) ∧
            Tyapp m l = REV_ASSOCD (Tyvar a) i (Tyvar a) ⇒
            l = [])
  ==> CARD (set (tyvars (TYPE_SUBST i t))) <= CARD (set (tyvars t)) -/
theorem renaming_CARD_LESS_OR_EQ' (i : Subst) :
    ∀ t, (∀ a m l, MEM a (tyvars t) ∧ MEM (Tyvar a) (MAP Prod.snd i) ∧
        Tyapp m l = holSyntaxLib.REV_ASSOCD (Tyvar a) i (Tyvar a) → l = []) →
    CARD (LIST_TO_SET (tyvars (TYPE_SUBST i t))) ≤ CARD (LIST_TO_SET (tyvars t)) := by
  intro t h
  apply _root_.Aux.M15PartA.card_tyvars_subst i t
  intro a ha
  cases he : TYPE_SUBST i (Tyvar a) with
  | Tyvar b => simp [he,tyvars]
  | Tyapp m l =>
    have hmem : MEM (Tyvar a) (MAP Prod.snd i) := by
      rcases holSyntaxLib.REV_ASSOCD_MEM i (Tyvar a) (Tyvar a) with hmem | hid
      · exact List.mem_map_of_mem hmem
      · have he' : TYPE_SUBST i (Tyvar a) = Tyvar a := by simpa only [TYPE_SUBST] using hid
        rw [he] at he'
        contradiction
    have hl := h a m l ⟨ha,hmem,by simpa only [TYPE_SUBST] using he.symm⟩
    simp [he,hl,tyvars,holSyntaxLib.LIST_UNION]

/- HOL4: ∀n s.
    FINITE s ∧ (∀e. e ∈ s ⇒ FINITE e ∧ CARD e ≤ n) ⇒
    CARD (BIGUNION s) ≤ CARD s * n -/
theorem CARD_BIGUNION_BOUNDED_SETS {α : Type} [Nonempty α] :
    ∀ n (s : HOL.set (HOL.set α)), FINITE s ∧ (∀ e, HOL.IN e s → FINITE e ∧ CARD e ≤ n) →
      CARD (BIGUNION s) ≤ CARD s * n := by
  rintro n s ⟨hf,hb⟩
  obtain ⟨xs,hn,hxs⟩ := _root_.Aux.FINITE_list hf
  have he : s = LIST_TO_SET xs := funext (fun x => propext (hxs x))
  have hfin : ∀ e ∈ xs, FINITE e := fun e he => (hb e ((hxs e).mpr he)).1
  have hbound := (_root_.Aux.M15PartA.card_unions xs hfin).2
  rw [← he] at hbound
  rw [_root_.Aux.CARD_eq s xs hn hxs]
  exact Nat.le_trans hbound (_root_.Aux.M15PartA.sum_bound CARD xs n
    (fun e he => (hb e ((hxs e).mpr he)).2))

/- HOL4: ∀n s.
    FINITE s ∧ (∀e. e ∈ s ⇒ FINITE e ∧ CARD e ≤ n) ∧
    e ∈ s ∧ CARD e < n
    ⇒
    CARD (BIGUNION s) < CARD s * n -/
theorem CARD_BIGUNION_BOUNDED_SETS_LESS {α : Type} [Nonempty α] (e : HOL.set α) :
    ∀ n (s : HOL.set (HOL.set α)), FINITE s ∧ (∀ e, HOL.IN e s → FINITE e ∧ CARD e ≤ n) ∧ HOL.IN e s ∧
      CARD e < n → CARD (BIGUNION s) < CARD s * n := by
  rintro n s ⟨hf,hb,he,hlt⟩
  obtain ⟨xs,hn,hxs⟩ := _root_.Aux.FINITE_list hf
  have hset : s = LIST_TO_SET xs := funext (fun x => propext (hxs x))
  have hfin : ∀ e ∈ xs, FINITE e := fun e he => (hb e ((hxs e).mpr he)).1
  have hbound := (_root_.Aux.M15PartA.card_unions xs hfin).2
  rw [← hset] at hbound
  rw [_root_.Aux.CARD_eq s xs hn hxs]
  exact Nat.lt_of_le_of_lt hbound (_root_.Aux.M15PartA.sum_bound_strict CARD xs n
    (fun e he => (hb e ((hxs e).mpr he)).2) e ((hxs e).mp he) hlt)

/- HOL4: !a ty typs. type_size' (Tyvar a) = 1
  /\ type_size' (Tyapp ty typs) = 1 + (LENGTH typs) + (SUM $ MAP type_size' typs) -/
theorem type_size_eq :
    ∀ a ty typs, type_size' (Tyvar a) = 1 ∧
      type_size' (Tyapp ty typs) = 1 + LENGTH typs + SUM (MAP type_size' typs) := by
  intro a ty typs
  refine ⟨rfl, ?_⟩
  have h : ∀ ts, type1_size' ts = ts.length + SUM (MAP type_size' ts) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih => simp [type1_size', SUM, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  simp [type_size', h, Nat.add_assoc]

/- HOL4: !t t'. is_instance t t' /\ ~(is_instance t' t)
  ==> CARD (set (tyvars t')) < CARD (set (tyvars t))
    \/ type_size' t < type_size' t' -/
theorem is_instance_NOT_is_instance_imp' :
    ∀ t t', overloading_holSyntax.is_instance t t' ∧ ¬ (overloading_holSyntax.is_instance t' t) →
      CARD (LIST_TO_SET (tyvars t')) < CARD (LIST_TO_SET (tyvars t)) ∨ type_size' t < type_size' t' := by
  rintro t t' ⟨⟨s, hs⟩, hn⟩
  by_cases hsize : type_size' t < type_size' t'
  · exact Or.inr hsize
  have he : TYPE_SUBST s t = t' := hs.symm
  have happ : ∀ a m l, MEM a (tyvars t) → TYPE_SUBST s (Tyvar a) = Tyapp m l → l = [] := by
    intro a m l ha hl
    cases l with
    | nil => rfl
    | cons v vs =>
      have hh := type_size_TYPE_SUBST_LESS t s a m (v :: vs) ⟨ha, hl, by simp [LENGTH]⟩
      exact False.elim (hsize (he ▸ hh))
  have hlen : ∀ a, MEM a (tyvars t) → (tyvars (TYPE_SUBST s (Tyvar a))).length ≤ 1 := by
    intro a ha
    cases hh : TYPE_SUBST s (Tyvar a) with
    | Tyvar b => simp [hh, tyvars]
    | Tyapp m l => simp [hh, happ a m l ha hh, tyvars, holSyntaxLib.LIST_UNION]
  have hnot : ∀ r, TYPE_SUBST r t' ≠ t := by
    intro r hr
    exact hn ⟨r, hr.symm⟩
  apply Or.inl
  rw [← he]
  rcases is_instance_NOT_is_instance_imp s t t' ⟨he, hnot⟩ with ⟨a, m, l, ha, _, hh⟩ |
    ⟨a, b, hab, ha, hb, hh⟩
  · apply _root_.Aux.M15PartA.card_tyvars_loss s t hlen a ha
    exact Or.inl (by simp [hh, happ a m l ha hh, tyvars, holSyntaxLib.LIST_UNION])
  · exact _root_.Aux.M15PartA.card_tyvars_loss s t hlen a ha (Or.inr ⟨b, hb, Ne.symm hab, hh⟩)

/- HOL4: !e e' t t' r r' p.
  TYPE_SUBST e (TYPE_SUBST r p) = TYPE_SUBST r' p
  /\ TYPE_SUBST e' (TYPE_SUBST r' p) = TYPE_SUBST r p
  ==> equiv_ts_on r r' (tyvars p) -/
theorem equiv_ts_on_mg_sol {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ e e' (t : α) (t' : β) r r' p, TYPE_SUBST e (TYPE_SUBST r p) = TYPE_SUBST r' p ∧
      TYPE_SUBST e' (TYPE_SUBST r' p) = TYPE_SUBST r p → equiv_ts_on r r' (tyvars p) := by
  rintro e e' _ _ r r' p ⟨h, h'⟩
  obtain ⟨s, hs, he⟩ := bij_props_var_renaming e' e (TYPE_SUBST r' p) (TYPE_SUBST r p) ⟨h', h⟩
  exact (equiv_ts_on_tyvars r r' p).mpr ⟨s, hs, (he.trans h').symm⟩

/- HOL4: !e ty. var_renaming e ==> type_size' (TYPE_SUBST e ty) =  type_size' ty -/
theorem var_renaming_type_size :
    ∀ e ty, var_renaming e → type_size' (TYPE_SUBST e ty) = type_size' ty := by
  intro e ty he
  apply Nat.le_antisymm
  · have h := type_size_TYPE_SUBST (TYPE_SUBST e ty) (MAP SWAP e)
    rwa [var_renaming_SWAP_id e ty he] at h
  · exact type_size_TYPE_SUBST ty e

/- HOL4: !s' s vars. equiv_ts_on s s' vars
    ==> !a. MEM a vars ==> type_size' (TYPE_SUBST s (Tyvar a)) = type_size' (TYPE_SUBST s' (Tyvar a)) -/
theorem equiv_ts_on_type_size :
    ∀ s' s vars, equiv_ts_on s s' vars → ∀ a, MEM a vars →
      type_size' (TYPE_SUBST s (Tyvar a)) = type_size' (TYPE_SUBST s' (Tyvar a)) := by
  rintro s' s vars ⟨e, he, h⟩ a ha
  have hh := h a ha
  rw [← TYPE_SUBST_compose] at hh
  rw [hh, var_renaming_type_size e _ he]

/- HOL4: !s' s p. equiv_ts_on s s' (tyvars p)
    ==> type_size' (TYPE_SUBST s p) = type_size' (TYPE_SUBST s' p) -/
theorem equiv_ts_on_tyvars_type_size :
    ∀ s' s p, equiv_ts_on s s' (tyvars p) → type_size' (TYPE_SUBST s p) = type_size' (TYPE_SUBST s' p) := by
  intro s' s p h
  obtain ⟨e, he, hh⟩ := (equiv_ts_on_tyvars _ _ _).mp h
  rw [hh, var_renaming_type_size e _ he]

/- HOL4: !e p. var_renaming e
  ==> set (MAP (TYPE_SUBST e) (MAP Tyvar (tyvars p))) = set (MAP Tyvar (tyvars (TYPE_SUBST e p))) -/
theorem var_renaming_tyvars_comm :
    ∀ e p, var_renaming e →
      LIST_TO_SET (MAP (TYPE_SUBST e) (MAP Tyvar (tyvars p))) =
        LIST_TO_SET (MAP Tyvar (tyvars (TYPE_SUBST e p))) := by
  intro e p he
  funext v
  apply propext
  simp only [LIST_TO_SET, MAP, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := var_renaming_TYPE_SUBST_Tyvar e a _ ⟨he, rfl⟩
    refine ⟨b, ?_, hb.symm⟩
    change LIST_TO_SET (tyvars (TYPE_SUBST e p)) b
    rw [tyvars_TYPE_SUBST]
    refine ⟨a, ha, ?_⟩
    have hh : MEM b (tyvars (TYPE_SUBST e (Tyvar a))) := by simp [hb, tyvars, MEM]
    simpa only [TYPE_SUBST] using hh
  · rintro ⟨b, hb, rfl⟩
    have hm : LIST_TO_SET (tyvars (TYPE_SUBST e p)) b := hb
    rw [tyvars_TYPE_SUBST] at hm
    obtain ⟨a, ha, hab⟩ := hm
    obtain ⟨c, hc⟩ := var_renaming_TYPE_SUBST_Tyvar e a _ ⟨he, rfl⟩
    have hc' := hc
    simp only [TYPE_SUBST] at hc'
    simp only [hc', tyvars, MEM, List.mem_singleton] at hab
    subst c
    exact ⟨Tyvar a, ⟨a, ha, rfl⟩, hc⟩

/- HOL4: !e p. is_const_or_type p /\ var_renaming e
  ==> set (MAP (TYPE_SUBST e) (MAP Tyvar (FV p))) = set (MAP Tyvar (FV (LR_TYPE_SUBST e p))) -/
theorem var_renaming_FV_comm :
    ∀ e p, is_const_or_type p ∧ var_renaming e →
      LIST_TO_SET (MAP (TYPE_SUBST e) (MAP Tyvar (FV p))) = LIST_TO_SET (MAP Tyvar (FV (LR_TYPE_SUBST e p))) := by
  rintro e p ⟨hp, he⟩
  rcases _root_.Aux.M15PartA.node_cases p hp with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    simpa [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, FV, tvars]
      using var_renaming_tyvars_comm e t he

/- HOL4: !dep pqs i.
  EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ i < LENGTH pqs ==> set (FV (SND (EL i pqs))) ⊆ set (FV (FST (EL i pqs))) -/
theorem FV_SND_SUBSET_FST :
    ∀ dep pqs i, EVERY (UNCURRY dep) pqs ∧ monotone dep ∧ i < LENGTH pqs →
      SUBSET (LIST_TO_SET (FV (Prod.snd (EL i pqs)))) (LIST_TO_SET (FV (Prod.fst (EL i pqs)))) := by
  rintro dep pqs i ⟨he, hm, hi⟩
  have hd := (_root_.Aux.M15PartA.every_mem _ _).mp he _ (_root_.Aux.M15PartA.el_mem pqs i hi)
  exact (_root_.Aux.M15PartA.every_mem _ _).mp (hm _ _ hd)

/- HOL4: !rs rs' pqs.
    mg_sol_seq rs pqs /\ mg_sol_seq rs' pqs
    ==> !i. i < LENGTH rs ==>
    equiv_ts_on (EL i rs) (EL i rs') (FV (FST (EL i pqs))) -/
theorem mg_solution :
    ∀ rs rs' pqs, mg_sol_seq rs pqs ∧ mg_sol_seq rs' pqs → ∀ i, i < LENGTH rs →
      equiv_ts_on (EL i rs) (EL i rs') (FV (Prod.fst (EL i pqs))) := by
  rintro rs rs' ps ⟨h, h'⟩ i hi
  obtain ⟨es, _, he⟩ := h.2 rs' h'.1
  obtain ⟨fs, _, hf⟩ := h'.2 rs h.1
  have hi' : i < rs'.length := by have := h.1.2.1; have := h'.1.2.1; change i < rs.length at hi; omega
  have he' := he i hi
  have hf' := hf i hi'
  have hp := (mg_sol_seq_is_const_or_type rs ps i ⟨h, by change i < ps.length; rw [← h.1.2.1]; exact hi⟩).1
  rcases _root_.Aux.M15PartA.node_cases _ hp with ⟨t, ht⟩ | ⟨c, t, ht⟩
  all_goals
    rw [ht] at he' hf' ⊢
    change equal_ts_on _ _ (tyvars t) at he' hf'
    rw [equal_ts_on_tyvars, ← TYPE_SUBST_compose] at he' hf'
    exact equiv_ts_on_mg_sol (EL i es) (EL i fs) () () (EL i rs) (EL i rs') t ⟨he', hf'⟩

/- HOL4: !rs rs' pqs. mg_sol_seq rs pqs /\ mg_sol_seq rs' pqs
  ==>
    ?es. LENGTH es = LENGTH pqs
    /\ EVERY var_renaming es
    /\ !i. i < LENGTH rs ==>
    equal_ts_on (EL i rs) (MAP (TYPE_SUBST (EL i es) ## I) (EL i rs') ++ (EL i es)) (FV (FST (EL i pqs))) -/
theorem mg_solutions :
    ∀ rs rs' pqs, mg_sol_seq rs pqs ∧ mg_sol_seq rs' pqs →
      ∃ es, LENGTH es = LENGTH pqs ∧ EVERY var_renaming es ∧ ∀ i, i < LENGTH rs →
      equal_ts_on (EL i rs) (MAP (PAIR_MAP (TYPE_SUBST (EL i es)) I) (EL i rs') ++ EL i es)
        (FV (Prod.fst (EL i pqs))) := by
  rintro rs ts ps ⟨hr,ht⟩
  let P := fun i e => var_renaming e ∧ equal_ts_on (EL i rs)
    (MAP (PAIR_MAP (TYPE_SUBST e) I) (EL i ts) ++ e) (FV (EL i ps).1)
  obtain ⟨es,hlen,hp⟩ := _root_.Aux.M15PartA.choose_prefix P rs.length
    (fun i hi => mg_solution rs ts ps ⟨hr,ht⟩ i hi)
  refine ⟨es,hlen.trans hr.1.2.1,?_,?_⟩
  · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    intro e he
    obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp he
    have hel : EL i es = es[i] := by
      clear hp he hlen hei
      induction es generalizing i with
      | nil => simp at hi
      | cons a es ih =>
        cases i with
        | zero => rfl
        | succ i => exact ih i (by simpa using hi)
    rw [← hei,← hel]
    exact (hp i (by omega)).1
  · intro i hi
    exact (hp i hi).2

/- HOL4: !rs rs' pqs es es' i dep. mg_sol_seq rs pqs /\ mg_sol_seq rs' pqs
  /\ monotone dep
  /\ EVERY (UNCURRY dep) pqs
  /\ SUC i < LENGTH pqs
  /\ equal_ts_on (EL i rs) (MAP (TYPE_SUBST es ## I) (EL i rs') ++ es) (FV (FST (EL i pqs)))
  /\ equal_ts_on (EL (SUC i) rs) (MAP (TYPE_SUBST es' ## I) (EL (SUC i) rs') ++ es') (FV (FST (EL (SUC i) pqs)))
  /\ var_renaming es /\ var_renaming es'
  ==> equal_ts_on es es' (FV (LR_TYPE_SUBST (EL (SUC i) rs') (FST (EL (SUC i) pqs)))) -/
theorem mg_solution'' :
    ∀ rs rs' pqs es es' i dep, mg_sol_seq rs pqs ∧ mg_sol_seq rs' pqs ∧ monotone dep ∧
      EVERY (UNCURRY dep) pqs ∧ Nat.succ i < LENGTH pqs ∧
      equal_ts_on (EL i rs) (MAP (PAIR_MAP (TYPE_SUBST es) I) (EL i rs') ++ es) (FV (Prod.fst (EL i pqs))) ∧
      equal_ts_on (EL (Nat.succ i) rs) (MAP (PAIR_MAP (TYPE_SUBST es') I) (EL (Nat.succ i) rs') ++ es')
        (FV (Prod.fst (EL (Nat.succ i) pqs))) ∧ var_renaming es ∧ var_renaming es' →
      equal_ts_on es es' (FV (LR_TYPE_SUBST (EL (Nat.succ i) rs') (Prod.fst (EL (Nat.succ i) pqs)))) := by
  rintro rs ts ps e f i dep ⟨hr,ht,hm,hd,hi,he,hf,_,_⟩
  have hlr : rs.length = ps.length := hr.1.2.1
  have hlt : ts.length = ps.length := ht.1.2.1
  have hin : i+1 < ps.length := hi
  have hw := sol_seq_is_const_or_type rs ps i ⟨hr.1,by change i < ps.length; omega⟩
  have hwn := sol_seq_is_const_or_type rs ps (i+1) ⟨hr.1,hi⟩
  have hes := equal_ts_on_subset _ _ _ _ ⟨he,
    FV_SND_SUBSET_FST dep ps i ⟨hd,hm,by change i < ps.length; omega⟩⟩
  have hes' := (equal_ts_on_FV _ _ _ hw.2).mp hes
  have hfs' := (equal_ts_on_FV _ _ _ hwn.1).mp hf
  have her := hr.1.2.2 i (by omega)
  have het := ht.1.2.2 i (by omega)
  apply (equal_ts_on_FV _ _ _ (LR_TYPE_SUBST_type_preserving _ _ hwn.1)).mpr
  calc
    LR_TYPE_SUBST e (LR_TYPE_SUBST (EL (i+1) ts) (EL (i+1) ps).1) =
        LR_TYPE_SUBST e (LR_TYPE_SUBST (EL i ts) (EL i ps).2) := congrArg (LR_TYPE_SUBST e) het.symm
    _ = LR_TYPE_SUBST (EL i rs) (EL i ps).2 :=
      ((LR_TYPE_SUBST_compose (EL i ts) e (EL i ps).2 hw.2).trans hes'.symm)
    _ = LR_TYPE_SUBST (EL (i+1) rs) (EL (i+1) ps).1 := her
    _ = LR_TYPE_SUBST f (LR_TYPE_SUBST (EL (i+1) ts) (EL (i+1) ps).1) :=
      hfs'.trans (LR_TYPE_SUBST_compose (EL (i+1) ts) f (EL (i+1) ps).1 hwn.1).symm

/- HOL4: !rs rs' pqs dep.
    mg_sol_seq rs pqs /\ mg_sol_seq rs' pqs
    /\ monotone dep
    /\ EVERY (UNCURRY dep) pqs
    ==> ?es. var_renaming es /\
      !i. i < LENGTH rs ==>
      equal_ts_on (EL i rs) (MAP (TYPE_SUBST es ## I) (EL i rs') ++ es) (FV $ FST $ EL i pqs) -/
theorem mg_solution' :
    ∀ rs rs' pqs dep, mg_sol_seq rs pqs ∧ mg_sol_seq rs' pqs ∧ monotone dep ∧ EVERY (UNCURRY dep) pqs →
      ∃ es, var_renaming es ∧ ∀ i, i < LENGTH rs →
      equal_ts_on (EL i rs) (MAP (PAIR_MAP (TYPE_SUBST es) I) (EL i rs') ++ es) (FV (Prod.fst (EL i pqs))) := by
  rintro rs ts ps dep ⟨hr,ht,hm,hd⟩
  by_cases hn : rs.length = 0
  · exact ⟨[],var_renaming_nil,by intro i hi; change i < rs.length at hi; omega⟩
  obtain ⟨es,hlen,hevery,heq⟩ := mg_solutions rs ts ps ⟨hr,ht⟩
  have hlr : rs.length = ps.length := hr.1.2.1
  have hlt : ts.length = ps.length := ht.1.2.1
  have hle : es.length = ps.length := hlen
  have hev (i : Nat) (hi : i < ps.length) : var_renaming (EL i es) :=
    (_root_.Aux.M15PartA.every_mem _ _).mp hevery _ (_root_.Aux.M15PartA.el_mem es i (by omega))
  have hagree : ∀ i, i < rs.length →
      equal_ts_on (HD es) (EL i es) (FV (LR_TYPE_SUBST (EL i ts) (EL i ps).1)) := by
    intro i
    induction i with
    | zero => intro _; exact equal_ts_on_refl _ _
    | succ i ih =>
      intro hi
      have hip : i+1 < ps.length := by omega
      have hadj := mg_solution'' rs ts ps (EL i es) (EL (i+1) es) i dep
        ⟨hr,ht,hm,hd,hip,heq i (by change i < rs.length; omega),heq (i+1) hi,
          hev i (by omega),hev (i+1) hip⟩
      have hsub := sol_seq_FV_LR_TYPE_SUBST_FST_j_FST_i ps ts dep i (i+1)
        ⟨hm,hd,ht.1,by omega,hip⟩
      intro x hx
      exact (ih (by omega) x (hsub x hx)).trans (hadj x hx)
  refine ⟨HD es,hev 0 (by omega),?_⟩
  intro i hi
  have hip : i < ps.length := by change i < rs.length at hi; omega
  have hw := (mg_sol_seq_is_const_or_type rs ps i ⟨hr,hip⟩).1
  apply (equal_ts_on_FV _ _ _ hw).mpr
  have he := (equal_ts_on_FV _ _ _ hw).mp (heq i hi)
  have ha := (equal_ts_on_FV _ _ _ (LR_TYPE_SUBST_type_preserving _ _ hw)).mp (hagree i hi)
  exact he.trans ((LR_TYPE_SUBST_compose (EL i ts) (EL i es) (EL i ps).1 hw).symm.trans
    (ha.symm.trans (LR_TYPE_SUBST_compose (EL i ts) (HD es) (EL i ps).1 hw)))

/- HOL4: !dep k rs pqs. path_starting_at dep k rs pqs ==> k < LENGTH pqs /\ k < LENGTH rs -/
theorem path_starting_at_LENGTH :
    ∀ dep k rs pqs, path_starting_at dep k rs pqs → k < LENGTH pqs ∧ k < LENGTH rs := by
  intro dep k rs pqs h
  constructor
  · change k < pqs.length
    have he := h.2.2.1; have hk := h.2.1; omega
  · exact h.2.1

/- HOL4: !dep k rs pqs. path_starting_at dep k rs pqs
  ==> LAST pqs = EL (PRE $ LENGTH pqs) pqs
    /\ LAST rs = EL (PRE $ LENGTH rs) rs -/
theorem path_starting_at_LAST :
    ∀ dep k rs pqs, path_starting_at dep k rs pqs →
      LAST pqs = EL (PRE (LENGTH pqs)) pqs ∧ LAST rs = EL (PRE (LENGTH rs)) rs := by
  intro dep k rs pqs h
  have hl := path_starting_at_LENGTH dep k rs pqs h
  constructor
  · apply _root_.Aux.M15PartA.last_el pqs
    intro he; simp [he] at hl
  · apply _root_.Aux.M15PartA.last_el rs
    intro he; simp [he] at hl

/- HOL4: !k l rs pqs dep. k < l /\ l <= LENGTH pqs
  /\ path_starting_at dep k rs pqs ==>
  path_starting_at dep k (TAKE l rs) (TAKE l pqs) -/
theorem path_starting_at_shorten :
    ∀ k l rs pqs dep, k < l ∧ l ≤ LENGTH pqs ∧ path_starting_at dep k rs pqs →
      path_starting_at dep k (TAKE l rs) (TAKE l pqs) := by
  rintro k l rs pqs dep ⟨hkl, hle, h⟩
  obtain ⟨hw, hk, hl, hd, he, hs⟩ := h
  have hler : l ≤ rs.length := by change l ≤ pqs.length at hle; omega
  refine ⟨?_, ?_, by simp [hl], ?_, ?_, ?_⟩
  · exact (_root_.Aux.M15PartA.every_mem _ _).mpr fun x hx =>
      (_root_.Aux.M15PartA.every_mem _ _).mp hw x (List.mem_of_mem_take hx)
  · simpa [List.length_take, Nat.min_eq_left hler] using hkl
  · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    intro x hx
    rw [List.drop_take] at hx
    exact (_root_.Aux.M15PartA.every_mem _ _).mp hd x (List.mem_of_mem_take hx)
  · simpa only [_root_.Aux.M15PartA.el_take _ k l hkl] using he
  · simpa only [List.drop_take] using sol_seq_TAKE (rs.drop k) (pqs.drop k) (l-k)
      ⟨hs, by simp only [LENGTH, List.length_drop]; omega⟩

/- HOL4: !k dep. 0 < k ==>
  ((!rs pqs. k = LENGTH pqs ==> ~path_starting_at dep 0 rs pqs)
  <=> !k' rs pqs. k <= k' /\ k' = LENGTH pqs ==> ~path_starting_at dep 0 rs pqs) -/
theorem path_starting_at_shorten' :
    ∀ k dep, 0 < k → ((∀ rs pqs, k = LENGTH pqs → ¬ path_starting_at dep 0 rs pqs) ↔
        ∀ k' rs pqs, k ≤ k' ∧ k' = LENGTH pqs → ¬ path_starting_at dep 0 rs pqs) := by
  intro k dep hk
  constructor
  · rintro h k' rs pqs ⟨hle, he⟩ hp
    have hl : k ≤ pqs.length := by simpa [← he] using hle
    have ht := path_starting_at_shorten 0 k rs pqs dep ⟨hk, hl, hp⟩
    exact h _ _ (by simp [List.length_take, Nat.min_eq_left hl]) ht
  · intro h rs pqs he
    exact h k rs pqs ⟨Nat.le_refl _, he⟩

/- HOL4: !k rs pqs dep. path_starting_at dep k rs pqs ==>
  path_starting_at dep 0 (DROP k rs) (DROP k pqs) -/
theorem path_starting_at_0 :
    ∀ k rs pqs dep, path_starting_at dep k rs pqs → path_starting_at dep 0 (DROP k rs) (DROP k pqs) := by
  rintro k rs pqs dep ⟨hw, hk, hl, hd, he, hs⟩
  refine ⟨?_, ?_, by simp [hl], by simpa using hd, ?_, by simpa using hs⟩
  · exact hs.1
  · simp only [List.length_drop]; omega
  · simpa only [_root_.Aux.M15PartA.el_drop, Nat.add_zero] using he

/- HOL4: !k rs pqs dep e. var_renaming e /\ path_starting_at dep k rs pqs
  ==> path_starting_at dep k (MAP (λx. MAP (TYPE_SUBST e ## I) x ++ e) rs) pqs -/
theorem path_starting_at_var_renaming :
    ∀ k rs pqs dep e, var_renaming e ∧ path_starting_at dep k rs pqs →
      path_starting_at dep k (MAP (fun x => MAP (PAIR_MAP (TYPE_SUBST e) I) x ++ e) rs) pqs := by
  rintro k rs ps dep e ⟨he, hw, hk, hl, hd, hi, hs⟩
  refine ⟨hw, by simpa, by simpa using hl, hd, ?_, ?_⟩
  · rw [_root_.Aux.M15PartA.el_map _ rs k hk]
    exact (equiv_ts_on_compose e [] (EL k rs) (FV (EL k ps).1) he).mpr hi
  · simpa only [MAP, List.map_drop] using sol_seq_TYPE_SUBST (rs.drop k) (ps.drop k) e hs

/- HOL4: !dep rs pqs. path_starting_at dep 0 rs pqs
  ==> ?rs' s. path_starting_at dep 0 rs' pqs /\ var_renaming s
    /\ equal_ts_on [] (HD rs') (FV $ FST $ HD pqs)
    /\ !i. i < LENGTH pqs ==>
      equal_ts_on (EL i rs) (MAP (TYPE_SUBST s ## I) (EL i rs') ++ s) (FV $ FST $ EL i pqs)
      /\ equal_ts_on (EL i rs) (MAP (TYPE_SUBST s ## I) (EL i rs') ++ s) (FV $ SND $ EL i pqs) -/
theorem path_starting_at_norm :
    ∀ dep rs pqs, path_starting_at dep 0 rs pqs → ∃ rs' s, path_starting_at dep 0 rs' pqs ∧ var_renaming s ∧
      equal_ts_on [] (HD rs') (FV (Prod.fst (HD pqs))) ∧ ∀ i, i < LENGTH pqs →
      equal_ts_on (EL i rs) (MAP (PAIR_MAP (TYPE_SUBST s) I) (EL i rs') ++ s) (FV (Prod.fst (EL i pqs))) ∧
      equal_ts_on (EL i rs) (MAP (PAIR_MAP (TYPE_SUBST s) I) (EL i rs') ++ s) (FV (Prod.snd (EL i pqs))) := by
  intro dep rs ps hp
  obtain ⟨e,he,hh⟩ := hp.2.2.2.2.1
  let f : Subst → Subst := fun s => MAP (PAIR_MAP (TYPE_SUBST e) I) s ++ e
  refine ⟨rs.map f, MAP SWAP e,
    path_starting_at_var_renaming 0 rs ps dep e ⟨he,hp⟩,
    var_renaming_SWAP_IMP e he, ?_, ?_⟩
  · change equal_ts_on [] (EL 0 (rs.map f)) (FV (HD ps).1)
    rw [_root_.Aux.M15PartA.el_map f rs 0 hp.2.1]
    exact hh
  · intro i hi
    have hir : i < rs.length := by rw [hp.2.2.1]; exact hi
    rw [_root_.Aux.M15PartA.el_map f rs i hir]
    have hw := (_root_.Aux.M15PartA.every_mem _ _).mp hp.1 _ (_root_.Aux.M15PartA.el_mem ps i hi)
    have hall (x : Node) (hx : is_const_or_type x) :
        equal_ts_on (EL i rs) (MAP (PAIR_MAP (TYPE_SUBST (MAP SWAP e)) I) (f (EL i rs)) ++ MAP SWAP e) (FV x) := by
      apply (equal_ts_on_FV _ _ x hx).mpr
      calc
        LR_TYPE_SUBST (EL i rs) x =
            LR_TYPE_SUBST (MAP SWAP e) (LR_TYPE_SUBST e (LR_TYPE_SUBST (EL i rs) x)) :=
          (var_renaming_SWAP_LR_id e _ ⟨he,LR_TYPE_SUBST_type_preserving x (EL i rs) hx⟩).symm
        _ = LR_TYPE_SUBST (MAP SWAP e) (LR_TYPE_SUBST (f (EL i rs)) x) :=
          congrArg (LR_TYPE_SUBST (MAP SWAP e)) (LR_TYPE_SUBST_compose (EL i rs) e x hx)
        _ = LR_TYPE_SUBST (MAP (PAIR_MAP (TYPE_SUBST (MAP SWAP e)) I) (f (EL i rs)) ++ MAP SWAP e) x :=
          LR_TYPE_SUBST_compose (f (EL i rs)) (MAP SWAP e) x hx
    exact ⟨hall _ hw.1,hall _ hw.2⟩

/- HOL4: !t t'. is_instance_LR t' t =
  (is_const_or_type t /\ is_const_or_type t'
  /\ ?s. LR_TYPE_SUBST s t' = t) -/
theorem is_instance_LR_eq :
    ∀ t t', is_instance_LR t' t ↔ is_const_or_type t ∧ is_const_or_type t' ∧ ∃ s, LR_TYPE_SUBST s t' = t := by
  intro t t'
  cases t with
  | inl t =>
    cases t' with
    | inl u => simp [is_instance_LR, is_const_or_type, is_instance, LR_TYPE_SUBST, SUM_MAP, eq_comm]
    | inr u => cases u <;> simp [is_instance_LR, is_const_or_type, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT]
  | inr t =>
    cases t' with
    | inl u => cases t <;> simp [is_instance_LR, is_const_or_type, LR_TYPE_SUBST, SUM_MAP]
    | inr u =>
      cases t <;> cases u <;> simp [is_instance_LR, is_const_or_type, is_instance, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, eq_comm]
      constructor
      · rintro ⟨m, t, ⟨h1, h2⟩, u, ⟨h3, h4⟩, s, hs⟩
        subst_vars
        exact ⟨rfl, s, rfl⟩
      · rintro ⟨he, s, hs⟩
        subst_vars
        exact ⟨_, _, ⟨rfl, rfl⟩, _, ⟨rfl, rfl⟩, s, rfl⟩

/- HOL4: !t i. is_const_or_type t ==> is_instance_LR t (LR_TYPE_SUBST i t) -/
theorem is_instance_LR_simps :
    ∀ t i, is_const_or_type t → is_instance_LR t (LR_TYPE_SUBST i t) := by
  intro t i ht
  exact (is_instance_LR_eq _ _).mpr ⟨LR_TYPE_SUBST_type_preserving t i ht, ht, i, rfl⟩

/- HOL4: !t. is_const_or_type t ==> is_instance_LR t t -/
theorem is_instance_LR_refl :
    ∀ t, is_const_or_type t → is_instance_LR t t := by
  intro t ht
  simpa [LR_TYPE_SUBST_NIL t ht] using is_instance_LR_simps t [] ht

/- HOL4: !p q i. is_const_or_type p /\ is_const_or_type q
    /\ is_instance_LR p q ==> is_instance_LR p (LR_TYPE_SUBST i q) -/
theorem is_instance_LR_simps'' :
    ∀ p q i, is_const_or_type p ∧ is_const_or_type q ∧ is_instance_LR p q →
      is_instance_LR p (LR_TYPE_SUBST i q) := by
  rintro p q i ⟨hp, hq, hi⟩
  obtain ⟨_, _, s, hs⟩ := (is_instance_LR_eq q p).mp hi
  apply (is_instance_LR_eq _ _).mpr
  refine ⟨LR_TYPE_SUBST_type_preserving q i hq, hp, s.map (Prod.map (TYPE_SUBST i) id) ++ i, ?_⟩
  rw [← LR_TYPE_SUBST_compose s i p hp, hs]

/- HOL4: !p q s. var_renaming s /\ is_const_or_type p /\ is_const_or_type q
  ==> is_instance_LR (LR_TYPE_SUBST s p) q = is_instance_LR p q -/
theorem is_instance_LR_var_renaming1 :
    ∀ p q s, var_renaming s ∧ is_const_or_type p ∧ is_const_or_type q →
      (is_instance_LR (LR_TYPE_SUBST s p) q ↔ is_instance_LR p q) := by
  intro p q s ⟨hs, hp, hq⟩
  constructor
  · intro h
    obtain ⟨_, _, r, hr⟩ := (is_instance_LR_eq _ _).mp h
    apply (is_instance_LR_eq _ _).mpr
    exact ⟨hq, hp, s.map (Prod.map (TYPE_SUBST r) id) ++ r,
      (LR_TYPE_SUBST_compose s r p hp).symm.trans hr⟩
  · intro h
    obtain ⟨_, _, r, hr⟩ := (is_instance_LR_eq _ _).mp h
    apply (is_instance_LR_eq _ _).mpr
    refine ⟨hq, LR_TYPE_SUBST_type_preserving p s hp,
      (MAP SWAP s).map (Prod.map (TYPE_SUBST r) id) ++ r, ?_⟩
    rw [← LR_TYPE_SUBST_compose _ _ _ (LR_TYPE_SUBST_type_preserving p s hp),
      var_renaming_SWAP_LR_id s p ⟨hs, hp⟩, hr]

/- HOL4: !p q i. var_renaming i /\ is_const_or_type p /\ is_const_or_type q
  ==> is_instance_LR p (LR_TYPE_SUBST i q) = is_instance_LR p q -/
theorem is_instance_LR_var_renaming2 :
    ∀ p q i, var_renaming i ∧ is_const_or_type p ∧ is_const_or_type q →
      (is_instance_LR p (LR_TYPE_SUBST i q) ↔ is_instance_LR p q) := by
  intro p q i ⟨hi, hp, hq⟩
  constructor
  · intro h
    have hh := is_instance_LR_simps'' p (LR_TYPE_SUBST i q) (MAP SWAP i)
      ⟨hp, LR_TYPE_SUBST_type_preserving q i hq, h⟩
    rwa [var_renaming_SWAP_LR_id i q ⟨hi, hq⟩] at hh
  · exact fun h => is_instance_LR_simps'' p q i ⟨hp, hq, h⟩

/- HOL4: !p q s. var_renaming s /\ is_const_or_type p /\ is_const_or_type q
  ==> is_instance_LR (LR_TYPE_SUBST s p) (LR_TYPE_SUBST s q) = is_instance_LR p q -/
theorem is_instance_LR_var_renaming12 :
    ∀ p q s, var_renaming s ∧ is_const_or_type p ∧ is_const_or_type q →
      (is_instance_LR (LR_TYPE_SUBST s p) (LR_TYPE_SUBST s q) ↔ is_instance_LR p q) := by
  intro p q s ⟨hs, hp, hq⟩
  rw [is_instance_LR_var_renaming1 p _ s ⟨hs, hp, LR_TYPE_SUBST_type_preserving q s hq⟩,
    is_instance_LR_var_renaming2 p q s ⟨hs, hp, hq⟩]

/- HOL4: !x y. is_const_or_type x /\ is_const_or_type y
  /\ equiv x y ==> is_instance_LR x y /\ is_instance_LR y x -/
theorem equiv_is_instance_LR :
    ∀ x y, is_const_or_type x ∧ is_const_or_type y ∧ equiv x y → is_instance_LR x y ∧ is_instance_LR y x := by
  rintro x y ⟨hx, hy, s, hs, he⟩
  constructor
  · apply (is_instance_LR_eq _ _).mpr
    exact ⟨hy, hx, MAP SWAP s, by rw [he, var_renaming_SWAP_LR_id s y ⟨hs, hy⟩]⟩
  · exact (is_instance_LR_eq _ _).mpr ⟨hx, hy, s, he.symm⟩

/- HOL4: !dep k. (!pqs rs. path_starting_at dep k rs pqs
  ==> ~is_instance_LR (FST $ HD pqs) (LR_TYPE_SUBST (LAST rs) (SND $ LAST pqs)))
  <=>
  (!pqs rs. path_starting_at dep k rs pqs
  ==> !i. k <= i /\ i < LENGTH pqs ==> ~is_instance_LR (FST $ HD pqs) (LR_TYPE_SUBST (EL i rs) (SND $ EL i pqs))) -/
theorem path_starting_at_not_is_instance_LR_eq :
    ∀ dep k, (∀ pqs rs, path_starting_at dep k rs pqs →
        ¬ (is_instance_LR (Prod.fst (HD pqs)) (LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs))))) ↔
    ∀ pqs rs, path_starting_at dep k rs pqs → ∀ i, k ≤ i ∧ i < LENGTH pqs →
      ¬ (is_instance_LR (Prod.fst (HD pqs)) (LR_TYPE_SUBST (EL i rs) (Prod.snd (EL i pqs)))) := by
  intro dep k
  constructor
  · rintro h ps rs hp i ⟨hki,hi⟩
    have hir : i < rs.length := by rw [hp.2.2.1]; exact hi
    have hshort := path_starting_at_shorten k (i+1) rs ps dep ⟨by omega,by omega,hp⟩
    have hlast {α : Type} [Nonempty α] (xs : List α) (hi : i < xs.length) :
        LAST (TAKE (i+1) xs) = EL i xs := by
      have hl : (TAKE (i+1) xs).length = i+1 := by simp [TAKE,Nat.min_eq_left (by omega : i+1 ≤ xs.length)]
      have hn : TAKE (i+1) xs ≠ [] := by
        intro he
        have hz : (TAKE (i+1) xs).length = 0 := by rw [he]; rfl
        omega
      rw [_root_.Aux.M15PartA.last_el _ hn,hl]
      simpa only [Nat.add_sub_cancel] using _root_.Aux.M15PartA.el_take xs i (i+1) (by omega)
    have hhd : HD (TAKE (i+1) ps) = HD ps := by cases ps <;> rfl
    simpa only [hhd,hlast rs hir,hlast ps hi] using h (TAKE (i+1) ps) (TAKE (i+1) rs) hshort
  · intro h ps rs hp
    have hk := (path_starting_at_LENGTH dep k rs ps hp).1
    change k < ps.length at hk
    have hl := hp.2.2.1
    have hps : ps ≠ [] := by
      intro he
      have hz : ps.length = 0 := by rw [he]; rfl
      omega
    have hrs : rs ≠ [] := by
      intro he
      have hz : rs.length = 0 := by rw [he]; rfl
      omega
    have hh := h ps rs hp (ps.length-1) ⟨by omega,by change ps.length-1 < ps.length; omega⟩
    have hro : EL (ps.length-1) rs = LAST rs := by
      rw [← hl]
      exact (_root_.Aux.M15PartA.last_el rs hrs).symm
    simpa only [hro,← _root_.Aux.M15PartA.last_el ps hps] using hh

/- HOL4: is_instance_LR = is_instance_LR_compute -/
theorem is_instance_LR_equiv :
    is_instance_LR = is_instance_LR_compute := by
  funext p q
  apply propext
  cases p with
  | inl t =>
    cases q with
    | inl u => exact instance_subst_completeness t u
    | inr q => cases q <;> simp [is_instance_LR, is_instance_LR_compute, instance_LR_compute, IS_SOME]
  | inr p =>
    cases q with
    | inl u => cases p <;> simp [is_instance_LR, is_instance_LR_compute, instance_LR_compute, IS_SOME]
    | inr q =>
      cases p <;> cases q <;> simp only [is_instance_LR, is_instance_LR_compute, instance_LR_compute]
      all_goals try simp [IS_SOME]
      rename_i c t d u
      by_cases he : c = d
      · subst d
        simp only [if_pos rfl]
        change _ ↔ IS_SOME (instance_subst [(u,t)] [] [])
        have hi := instance_subst_completeness t u
        constructor
        · rintro ⟨m, v, ⟨hm, hv⟩, w, ⟨_, hw⟩, h⟩
          subst m v w
          exact hi.mp h
        · intro h
          exact ⟨c, t, ⟨rfl, rfl⟩, u, ⟨rfl, rfl⟩, hi.mpr h⟩
      · simp only [if_neg he]
        constructor
        · rintro ⟨m, v, ⟨hm, _⟩, w, ⟨hd, _⟩, _⟩
          exact he (hm.trans hd.symm)
        · intro h; exact h.elim

/- HOL4: !x y z a. instance_subst_LR (INR x) (INL y) = NONE
  /\ instance_subst_LR (INL y) (INR x) = NONE -/
theorem instance_subst_LR_simps {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ x y (z : α) (a : β), instance_subst_LR (Sum.inr x) (Sum.inl y) = none ∧
      instance_subst_LR (Sum.inl y) (Sum.inr x) = none := by
  intro x y z a
  cases x <;> exact ⟨rfl, rfl⟩

/- HOL4: !x z a. instance_subst_LR (INR x) (INR z) = SOME a
    ==> ?m ty ty'. x = Const m ty /\ z = Const m ty' -/
theorem instance_subst_LR_imp :
    ∀ x z a, instance_subst_LR (Sum.inr x) (Sum.inr z) = some a → ∃ m ty ty', x = Const m ty ∧ z = Const m ty' := by
  intro x z a h
  cases x <;> cases z <;> simp only [instance_subst_LR, instance_LR_compute, OPTION_MAP] at h
  all_goals try contradiction
  rename_i c t d u
  by_cases he : c = d
  · subst d; exact ⟨c, t, u, rfl, rfl⟩
  · simp [he] at h

/- HOL4: (!p p' e. instance_subst_LR p p' = SOME e ==> p' = LR_TYPE_SUBST e p)
  /\ (!p p'. IS_SOME (instance_subst_LR p p') <=> is_instance_LR p p') -/
theorem instance_subst_LR_eq :
    (∀ p p' e, instance_subst_LR p p' = some e →
        p' = LR_TYPE_SUBST e p) ∧ ∀ p p', IS_SOME (instance_subst_LR p p') ↔ is_instance_LR p p' := by
  have aux : ∀ t u e, OPTION_MAP Prod.fst (instance_subst [(u,t)] [] []) = some e →
      u = TYPE_SUBST e t := by
    intro t u e h
    cases hs : instance_subst [(u,t)] [] [] with
    | none => simp [hs, OPTION_MAP] at h
    | some v =>
      rcases v with ⟨s,n⟩
      have he : s = e := Option.some.inj (by simpa only [hs, OPTION_MAP] using h)
      subst e
      exact instance_subst_soundness t u s n hs
  constructor
  · intro p q e hs
    cases p with
    | inl t =>
      cases q with
      | inl u => exact congrArg Sum.inl (aux t u e hs)
      | inr q => cases q <;> simp [instance_subst_LR, instance_LR_compute, OPTION_MAP] at hs
    | inr p =>
      cases p <;> cases q <;> simp only [instance_subst_LR, instance_LR_compute, OPTION_MAP] at hs
      all_goals try contradiction
      rename_i c t q
      cases q <;> simp only [instance_LR_compute] at hs
      all_goals try contradiction
      rename_i d u
      by_cases he : c = d
      · subst d
        simp only [if_pos rfl] at hs
        simpa [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT] using
          congrArg (fun t => (Sum.inr (Const c t) : Node)) (aux t u e hs)
      · simp [he] at hs
  · intro p q
    rw [is_instance_LR_equiv]
    simp only [is_instance_LR_compute, instance_subst_LR]
    cases instance_LR_compute p q <;> rfl

/- HOL4: !p q. is_const_or_type p /\ is_const_or_type q ==> orth_LR p q = orth_LR q p -/
theorem orth_LR_symm :
    ∀ p q, is_const_or_type p ∧ is_const_or_type q → (orth_LR p q ↔ orth_LR q p) := by
  rintro p q ⟨hp, hq⟩
  rcases _root_.Aux.M15PartA.node_cases p hp with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    rcases _root_.Aux.M15PartA.node_cases q hq with ⟨u, rfl⟩ | ⟨d, u, rfl⟩ <;>
    simp [orth_LR, orth_ci, orth_ty_symm, ne_comm]

/- HOL4: !x y. is_const_or_type x /\ is_const_or_type y
  ==> ~orth_LR x y = ?t. is_const_or_type t /\ is_instance_LR x t /\ is_instance_LR y t -/
theorem orth_LR_is_instance_LR_equiv :
    ∀ x y, is_const_or_type x ∧ is_const_or_type y →
      (¬ (orth_LR x y) ↔ ∃ t, is_const_or_type t ∧ is_instance_LR x t ∧ is_instance_LR y t) := by
  rintro x y ⟨hx,hy⟩
  rcases _root_.Aux.M15PartA.node_cases x hx with ⟨t,rfl⟩ | ⟨c,t,rfl⟩ <;>
    rcases _root_.Aux.M15PartA.node_cases y hy with ⟨u,rfl⟩ | ⟨d,u,rfl⟩
  · change (¬ ¬ ∃ v, is_instance t v ∧ is_instance u v) ↔ _
    rw [Classical.not_not]
    constructor
    · rintro ⟨v,ht,hu⟩
      exact ⟨Sum.inl v, trivial, ht, hu⟩
    · rintro ⟨z,_,ht,hu⟩
      cases z with
      | inl v => exact ⟨v,ht,hu⟩
      | inr v => exact False.elim ht
  · constructor
    · intro hn; exact (hn trivial).elim
    · rintro ⟨z,_,ht,hu⟩
      cases z with
      | inl v => exact False.elim hu
      | inr v => exact False.elim ht
  · constructor
    · intro hn; exact (hn trivial).elim
    · rintro ⟨z,_,ht,hu⟩
      cases z with
      | inl v => exact False.elim ht
      | inr v => exact False.elim hu
  · constructor
    · intro hn
      have hcd : c = d := Classical.not_not.mp (fun h => hn (Or.inl h))
      subst d
      have hcommon : ∃ v, is_instance t v ∧ is_instance u v :=
        Classical.not_not.mp (fun h => hn (Or.inr h))
      obtain ⟨v,ht,hu⟩ := hcommon
      exact ⟨Sum.inr (Const c v), trivial, ⟨c,t,v,rfl,rfl,ht⟩, ⟨c,u,v,rfl,rfl,hu⟩⟩
    · rintro ⟨z,_,ht,hu⟩ ho
      cases z with
      | inl v => exact False.elim ht
      | inr v =>
        obtain ⟨m,a,b,he,rfl,hit⟩ := ht
        obtain ⟨rfl,rfl⟩ := term.Const.inj he
        obtain ⟨n,a,b',he,he',hiu⟩ := hu
        obtain ⟨hd,hua⟩ := term.Const.inj he
        obtain ⟨hc,hwb⟩ := term.Const.inj he'
        have hdc : d = c := hd.trans hc.symm
        have horth : orth_ty t u := by simpa [orth_LR,orth_ci,hdc] using ho
        exact horth ⟨b,hit,by simpa only [← hua, ← hwb] using hiu⟩

/- HOL4: !p q s. var_renaming s /\ is_const_or_type p /\ is_const_or_type q
  ==> (LR_TYPE_SUBST s p # q) = (p # q) -/
theorem orth_LR_var_renaming1 :
    ∀ p q s, var_renaming s ∧ is_const_or_type p ∧ is_const_or_type q →
      (orth_LR (LR_TYPE_SUBST s p) q ↔ orth_LR p q) := by
  rintro p q s ⟨hs, hp, hq⟩
  have hn : ¬ orth_LR (LR_TYPE_SUBST s p) q ↔ ¬ orth_LR p q := by
    rw [orth_LR_is_instance_LR_equiv _ _ ⟨LR_TYPE_SUBST_type_preserving p s hp, hq⟩,
      orth_LR_is_instance_LR_equiv _ _ ⟨hp, hq⟩]
    constructor
    · rintro ⟨t, ht, hpt, hqt⟩
      exact ⟨t, ht, (is_instance_LR_var_renaming1 p t s ⟨hs, hp, ht⟩).mp hpt, hqt⟩
    · rintro ⟨t, ht, hpt, hqt⟩
      exact ⟨t, ht, (is_instance_LR_var_renaming1 p t s ⟨hs, hp, ht⟩).mpr hpt, hqt⟩
  constructor
  · intro ha
    apply Classical.byContradiction
    intro hb
    exact (hn.mpr hb) ha
  · intro ha
    apply Classical.byContradiction
    intro hb
    exact (hn.mp hb) ha

/- HOL4: !p q s. var_renaming s /\ is_const_or_type p /\ is_const_or_type q
  ==> (p # LR_TYPE_SUBST s q) = (p # q) -/
theorem orth_LR_var_renaming2 :
    ∀ p q s, var_renaming s ∧ is_const_or_type p ∧ is_const_or_type q →
      (orth_LR p (LR_TYPE_SUBST s q) ↔ orth_LR p q) := by
  rintro p q s ⟨hs, hp, hq⟩
  exact (orth_LR_symm p _ ⟨hp, LR_TYPE_SUBST_type_preserving q s hq⟩).trans
    ((orth_LR_var_renaming1 q p s ⟨hs, hq, hp⟩).trans (orth_LR_symm q p ⟨hq, hp⟩))

/- HOL4: is_const_or_type p ==> ~(orth_LR p p) -/
theorem orth_LR_simps1 (p : Node) :
    is_const_or_type p → ¬ (orth_LR p p) := by
  intro hp
  rcases _root_.Aux.M15PartA.node_cases p hp with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    simp [orth_LR, orth_ci, orth_ty_simp]

/- HOL4: is_const_or_type p ==> ~(orth_LR (LR_TYPE_SUBST s p) p) -/
theorem orth_LR_simps2 (p : Node) (s : Subst) :
    is_const_or_type p → ¬ (orth_LR (LR_TYPE_SUBST s p) p) := by
  intro hp
  rcases _root_.Aux.M15PartA.node_cases p hp with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    simpa [orth_LR, orth_ci, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT]
      using orth_ty_simp'' t s

/- HOL4: is_const_or_type p ==> ~(orth_LR p (LR_TYPE_SUBST s p)) -/
theorem orth_LR_simps3 (p : Node) (s : Subst) :
    is_const_or_type p → ¬ (orth_LR p (LR_TYPE_SUBST s p)) := by
  intro hp ho
  exact orth_LR_simps2 p s hp ((orth_LR_symm p _ ⟨hp, LR_TYPE_SUBST_type_preserving p s hp⟩).mp ho)

/- HOL4: !rs rs' pqs dep es.
  sol_seq rs' pqs
  /\ EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ sol_seq rs pqs
  /\ LENGTH es = LENGTH rs
  /\ (!i. i < LENGTH rs ==>
    equal_ts_on (MAP (TYPE_SUBST (EL i es) ## I) (EL i rs) ++ (EL i es)) (EL i rs') (FV (FST (EL i pqs))))
  ==>
    !i. i < LENGTH rs ==>
    equal_ts_on (MAP (TYPE_SUBST (EL i es) ## I) (EL i rs) ++ (EL i es)) (EL i rs') (FV (SND (EL i pqs))) -/
theorem sol_mon_prop :
    ∀ rs rs' pqs dep es, sol_seq rs' pqs ∧ EVERY (UNCURRY dep) pqs ∧ monotone dep ∧ sol_seq rs pqs ∧
      LENGTH es = LENGTH rs ∧ (∀ i, i < LENGTH rs →
        equal_ts_on (MAP (PAIR_MAP (TYPE_SUBST (EL i es)) I) (EL i rs) ++ EL i es) (EL i rs')
        (FV (Prod.fst (EL i pqs)))) → ∀ i, i < LENGTH rs →
    equal_ts_on (MAP (PAIR_MAP (TYPE_SUBST (EL i es)) I) (EL i rs) ++ EL i es) (EL i rs')
        (FV (Prod.snd (EL i pqs))) := by
  rintro rs rs' ps dep es ⟨hs', hd, hm, hs, hl, he⟩ i hi
  exact equal_ts_on_subset _ _ _ _ ⟨he i hi, FV_SND_SUBSET_FST dep ps i ⟨hd, hm, by
    have hh := hs.2.1
    change i < ps.length
    change i < rs.length at hi
    omega⟩⟩

/- HOL4: !i j rs rs' pqs dep es.
  sol_seq rs' pqs
  /\ EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ sol_seq rs pqs
  /\ LENGTH es = LENGTH rs
  /\ j < LENGTH pqs
  /\ i < j
  /\ (!i. i < j ==>
    equal_ts_on (MAP (TYPE_SUBST (EL i es) ## I) (EL i rs) ++ (EL i es)) (EL i rs') (FV (FST (EL i pqs))))
  ==>
    equal_ts_on (MAP (TYPE_SUBST (EL i es) ## I) (EL i rs) ++ (EL i es)) (EL i rs') (FV (SND (EL i pqs))) -/
theorem sol_mon_prop' :
    ∀ i j rs rs' pqs dep es, sol_seq rs' pqs ∧ EVERY (UNCURRY dep) pqs ∧ monotone dep ∧ sol_seq rs pqs ∧
      LENGTH es = LENGTH rs ∧ j < LENGTH pqs ∧ i < j ∧ (∀ i, i < j →
        equal_ts_on (MAP (PAIR_MAP (TYPE_SUBST (EL i es)) I) (EL i rs) ++ EL i es) (EL i rs')
        (FV (Prod.fst (EL i pqs)))) →
    equal_ts_on (MAP (PAIR_MAP (TYPE_SUBST (EL i es)) I) (EL i rs) ++ EL i es) (EL i rs')
        (FV (Prod.snd (EL i pqs))) := by
  rintro i j rs rs' ps dep es ⟨hs', hd, hm, hs, hl, hj, hij, he⟩
  exact equal_ts_on_subset _ _ _ _ ⟨he i hij, FV_SND_SUBSET_FST dep ps i ⟨hd, hm, by omega⟩⟩

/- HOL4: !rs pqs dep. monotone dep
  /\ path_starting_at dep 0 rs pqs
  ==> mg_sol_seq rs pqs -/
theorem path_starting_at_0_mg_sol :
    ∀ rs pqs dep, monotone dep ∧ path_starting_at dep 0 rs pqs → mg_sol_seq rs pqs := by
  rintro rs ps dep ⟨hm,hp⟩
  have hs : sol_seq rs ps := by simpa using hp.2.2.2.2.2
  have hd : EVERY (UNCURRY dep) ps := by simpa using hp.2.2.2.1
  refine ⟨hs,?_⟩
  intro ts ht
  have hlr : rs.length = ps.length := hs.2.1
  have hlt : ts.length = ps.length := ht.2.1
  have hn : 0 < rs.length := hp.2.1
  have hw0 := (sol_seq_is_const_or_type rs ps 0 ⟨hs,by change 0 < ps.length; omega⟩).1
  obtain ⟨a,ha,hainv⟩ := hp.2.2.2.2.1
  have hinv : LR_TYPE_SUBST a (LR_TYPE_SUBST (HD rs) (HD ps).1) = (HD ps).1 := by
    have he := (equal_ts_on_FV _ _ _ hw0).mp hainv
    exact (LR_TYPE_SUBST_compose (HD rs) a (HD ps).1 hw0).trans
      (he.symm.trans (LR_TYPE_SUBST_NIL _ hw0))
  let e := a.map (Prod.map (TYPE_SUBST (HD ts)) id) ++ HD ts
  have he : ∀ i, i < rs.length →
      LR_TYPE_SUBST e (LR_TYPE_SUBST (EL i rs) (EL i ps).1) =
        LR_TYPE_SUBST (EL i ts) (EL i ps).1 := by
    intro i
    induction i with
    | zero =>
      intro _
      change LR_TYPE_SUBST e (LR_TYPE_SUBST (HD rs) (HD ps).1) = _
      exact (LR_TYPE_SUBST_compose a (HD ts) (LR_TYPE_SUBST (HD rs) (HD ps).1)
        (LR_TYPE_SUBST_type_preserving _ _ hw0)).symm.trans
          (congrArg (LR_TYPE_SUBST (HD ts)) hinv)
    | succ i ih =>
      intro hi
      have hip : i < ps.length := by omega
      have hw := (sol_seq_is_const_or_type rs ps i ⟨hs,hip⟩).1
      have heq := (equal_ts_on_FV _ _ _ hw).mpr
        ((LR_TYPE_SUBST_compose (EL i rs) e (EL i ps).1 hw).symm.trans (ih (by omega)))
      have hsub := FV_SND_SUBSET_FST dep ps i ⟨hd,hm,hip⟩
      have hw' := (sol_seq_is_const_or_type rs ps i ⟨hs,hip⟩).2
      have heq' := (equal_ts_on_FV _ _ _ hw').mp
        (equal_ts_on_subset _ _ _ _ ⟨heq,hsub⟩)
      exact (congrArg (LR_TYPE_SUBST e) (hs.2.2 i hi).symm).trans
        ((LR_TYPE_SUBST_compose (EL i rs) e (EL i ps).2 hw').trans
          (heq'.trans (ht.2.2 i (by omega))))
  refine ⟨List.replicate rs.length e,by simp,?_⟩
  intro i hi
  have hel : EL i (List.replicate rs.length e) = e := by
    exact (List.mem_replicate.mp
      (_root_.Aux.M15PartA.el_mem (List.replicate rs.length e) i (by simpa using hi))).2
  rw [hel]
  have hw := (sol_seq_is_const_or_type rs ps i ⟨hs,by change i < ps.length; omega⟩).1
  exact (equal_ts_on_FV _ _ _ hw).mpr
    ((LR_TYPE_SUBST_compose (EL i rs) e (EL i ps).1 hw).symm.trans (he i hi))

/- HOL4: !rs pqs dep. monotone dep
  /\ sol_seq rs pqs
  /\ 0 < LENGTH pqs
  /\ set pqs SUBSET UNCURRY dep
  /\ invertible_on (HD rs) (FV (FST (HD pqs)))
  ==> mg_sol_seq rs pqs -/
theorem path_starting_at_0_mg_sol' :
    ∀ rs pqs dep, monotone dep ∧ sol_seq rs pqs ∧ 0 < LENGTH pqs ∧ SUBSET (LIST_TO_SET pqs) (UNCURRY dep) ∧
      invertible_on (HD rs) (FV (Prod.fst (HD pqs))) → mg_sol_seq rs pqs := by
  rintro rs ps dep ⟨hm, hs, hl, hd, hi⟩
  apply path_starting_at_0_mg_sol rs ps dep ⟨hm, ?_⟩
  have hw := sol_seq_is_const_or_type_FST rs ps 0 ⟨hs, hl⟩
  exact ⟨hs.1, by change 0 < rs.length; change 0 < ps.length at hl; have := hs.2.1; omega,
    hs.2.1, by simpa using (set_SUBSET_EVERY ps _).mp hd,
    (equiv_ts_on_symm _ _ _).mp ((invertible_on_equiv_ts_on_FV (HD rs) (HD ps).1 hw).mp hi),
    by simpa using hs⟩

/- HOL4: !rs pqs dep i.
  0 < LENGTH rs /\ i < LENGTH rs
  /\ equiv_ts_on [] (EL i rs) (FV (FST (EL i pqs)))
  /\ sol_seq rs pqs
  /\ EVERY (UNCURRY dep) pqs
  /\ monotone dep
  ==> mg_sol_seq (DROP i rs) (DROP i pqs) -/
theorem id_sol_mg_sol_equiv' :
    ∀ rs pqs dep i, 0 < LENGTH rs ∧ i < LENGTH rs ∧ equiv_ts_on [] (EL i rs) (FV (Prod.fst (EL i pqs))) ∧
      sol_seq rs pqs ∧ EVERY (UNCURRY dep) pqs ∧ monotone dep → mg_sol_seq (DROP i rs) (DROP i pqs) := by
  rintro rs ps dep i ⟨hl, hi, he, hs, hd, hm⟩
  have hp : path_starting_at dep i rs ps :=
    ⟨hs.1, hi, hs.2.1, ?_, he, sol_seq_DROP rs ps i ⟨hs, by omega⟩⟩
  · exact path_starting_at_0_mg_sol _ _ dep ⟨hm, path_starting_at_0 i rs ps dep hp⟩
  · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    intro p hp
    exact (_root_.Aux.M15PartA.every_mem _ _).mp hd p (List.mem_of_mem_drop hp)

/- HOL4: !pqs rs rs' dep n k.
  sol_seq rs pqs
  /\ LENGTH rs = SUC n
  /\ EVERY (UNCURRY dep) pqs
  /\ composable_dep dep
  /\ monotone dep
  /\ mg_sol_seq rs' (TAKE n pqs)
  /\ path_starting_at dep k rs' (TAKE n pqs)
  ==>
    is_instance_LR (LR_TYPE_SUBST (EL (PRE n) rs') (SND (EL (PRE n) pqs))) (FST (EL n pqs))
    \/
    is_instance_LR (FST (EL n pqs)) (LR_TYPE_SUBST (EL (PRE n) rs') (SND (EL (PRE n) pqs))) -/
theorem sol_ex_non_orth :
    ∀ pqs rs rs' dep n k, sol_seq rs pqs ∧ LENGTH rs = Nat.succ n ∧ EVERY (UNCURRY dep) pqs ∧
      composable_dep dep ∧ monotone dep ∧ mg_sol_seq rs' (TAKE n pqs) ∧
      path_starting_at dep k rs' (TAKE n pqs) →
      is_instance_LR (LR_TYPE_SUBST (EL (PRE n) rs') (Prod.snd (EL (PRE n) pqs))) (Prod.fst (EL n pqs)) ∨
      is_instance_LR (Prod.fst (EL n pqs)) (LR_TYPE_SUBST (EL (PRE n) rs') (Prod.snd (EL (PRE n) pqs))) := by
  rintro ps rs ts dep n k ⟨hr,hlen,hd,hc,hm,ht,hpath⟩
  have hlr : rs.length = n+1 := hlen
  have hlp : ps.length = n+1 := hr.2.1.symm.trans hlr
  have htake : (TAKE n ps).length = n := by simp [TAKE,hlp]
  have hlt : ts.length = n := ht.1.2.1.trans htake
  have hkn : k < n := by have hh := hpath.2.1; omega
  have hn : 0 < n := by omega
  have hnprev : n-1 < n := by omega
  have hnonnull {β : Type} (xs : List β) (hx : 0 < xs.length) : ¬ NULL xs := by
    cases xs <;> simp_all [NULL]
  have hp0 := path_starting_at_0 k ts (TAKE n ps) dep hpath
  have hdr := LAST_DROP ts k (hnonnull _ (by simp [hlt]; omega))
  have hdp := LAST_DROP (TAKE n ps) k (hnonnull _ (by simp [htake]; omega))
  have hlastt : LAST ts = EL (n-1) ts := by
    simpa only [hlt] using _root_.Aux.M15PartA.last_el ts (by
      intro h
      have hh : ts.length = 0 := by rw [h]; rfl
      omega)
  have hlastp : LAST (TAKE n ps) = EL (n-1) ps := by
    have hh := _root_.Aux.M15PartA.last_el (TAKE n ps)
      (by
        intro h
        have hh : (TAKE n ps).length = 0 := by rw [h]; rfl
        omega)
    simpa only [htake,_root_.Aux.M15PartA.el_take ps (n-1) n hnprev] using hh
  have hdn := (_root_.Aux.M15PartA.every_mem _ _).mp hd (EL n ps)
    (_root_.Aux.M15PartA.el_mem ps n (by omega))
  have hcases := hc _ _ (EL n ps).1 (EL n ps).2 ⟨hdn,hp0⟩
  dsimp only at hcases
  rw [hdr,hdp,hlastt,hlastp] at hcases
  change is_instance_LR _ _ ∨ is_instance_LR _ _
  rcases hcases with ha | hb | ho
  · exact Or.inr ha
  · exact Or.inl hb
  · have hpre := sol_seq_TAKE rs ps n ⟨hr,by omega⟩
    obtain ⟨es,_,he⟩ := ht.2 (TAKE n rs) hpre
    have he' := he (n-1) (by omega)
    rw [_root_.Aux.M15PartA.el_take ps (n-1) n hnprev,
      _root_.Aux.M15PartA.el_take rs (n-1) n hnprev] at he'
    have hwprev := sol_seq_is_const_or_type rs ps (n-1) ⟨hr,by change n-1 < ps.length; omega⟩
    have hwn := sol_seq_is_const_or_type rs ps n ⟨hr,by change n < ps.length; omega⟩
    have heq := (equal_ts_on_FV _ _ _ hwprev.2).mp
      (equal_ts_on_subset _ _ _ _ ⟨he',FV_SND_SUBSET_FST dep ps (n-1) ⟨hd,hm,by change n-1 < ps.length; omega⟩⟩)
    have hnext := hr.2.2 (n-1) (by omega)
    have hni : n-1+1 = n := by omega
    rw [hni] at hnext
    have hcommon := (LR_TYPE_SUBST_compose (EL (n-1) ts) (EL (n-1) es) (EL (n-1) ps).2 hwprev.2).trans
      (heq.trans hnext)
    have hwt := LR_TYPE_SUBST_type_preserving (EL (n-1) ps).2 (EL (n-1) ts) hwprev.2
    have hwc := LR_TYPE_SUBST_type_preserving (EL n ps).1 (EL n rs) hwn.1
    apply False.elim
    apply (orth_LR_is_instance_LR_equiv _ _ ⟨hwt,hwn.1⟩).mpr ?_ ho
    exact ⟨_,hwc,(is_instance_LR_eq _ _).mpr ⟨hwc,hwt,EL (n-1) es,hcommon⟩,
      (is_instance_LR_eq _ _).mpr ⟨hwc,hwn.1,EL n rs,rfl⟩⟩

/- HOL4: !pqs rs rs' dep p q k.
  sol_seq rs (pqs++[(p,q)])
  /\ set pqs SUBSET (UNCURRY dep)
  /\ (p,q) IN UNCURRY dep
  /\ composable_dep dep
  /\ monotone dep
  /\ mg_sol_seq rs' pqs
  /\ invertible_on (EL k rs') (FV (FST (EL k pqs)))
  /\ k < LENGTH rs'
  ==>
    is_instance_LR (LR_TYPE_SUBST (LAST rs') (SND (LAST pqs))) p
    \/
    is_instance_LR p (LR_TYPE_SUBST (LAST rs') (SND (LAST pqs))) -/
theorem sol_ex_non_orth' :
    ∀ pqs rs rs' dep p q k, sol_seq rs (pqs ++ [(p, q)]) ∧ SUBSET (LIST_TO_SET pqs) (UNCURRY dep) ∧
      HOL.IN (p, q) (UNCURRY dep) ∧ composable_dep dep ∧ monotone dep ∧ mg_sol_seq rs' pqs ∧
      invertible_on (EL k rs') (FV (Prod.fst (EL k pqs))) ∧ k < LENGTH rs' →
      is_instance_LR (LR_TYPE_SUBST (LAST rs') (Prod.snd (LAST pqs))) p ∨
      is_instance_LR p (LR_TYPE_SUBST (LAST rs') (Prod.snd (LAST pqs))) := by
  rintro ps rs ts dep p q k ⟨hs,hd,hdpq,hc,hm,ht,hinv,hk⟩
  have hlt : ts.length = ps.length := ht.1.2.1
  have hkn : k < ps.length := by change k < ts.length at hk; omega
  have hwp := (sol_seq_is_const_or_type ts ps k ⟨ht.1,hkn⟩).1
  have hdep : EVERY (UNCURRY dep) ps := (set_SUBSET_EVERY _ _).mp hd
  have hpath : path_starting_at dep k ts ps :=
    ⟨ht.1.1,hk,hlt,(_root_.Aux.M15PartA.every_mem _ _).mpr
      (fun p hp => (_root_.Aux.M15PartA.every_mem _ _).mp hdep p (List.mem_of_mem_drop hp)),
      (equiv_ts_on_symm _ _ _).mp ((invertible_on_equiv_ts_on_FV _ _ hwp).mp hinv),
      sol_seq_DROP ts ps k ⟨ht.1,by omega⟩⟩
  have hdfull : EVERY (UNCURRY dep) (ps ++ [(p,q)]) := by
    apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (_root_.Aux.M15PartA.every_mem _ _).mp hdep x hx
    · have he : x = (p,q) := List.mem_singleton.mp hx
      subst x
      exact hdpq
  have htake : TAKE ps.length (ps ++ [(p,q)]) = ps := by simp [TAKE]
  have ho := sol_ex_non_orth (ps ++ [(p,q)]) rs ts dep ps.length k
    ⟨hs,by simpa using hs.2.1,hdfull,hc,hm,
      by simpa only [htake] using ht,by simpa only [htake] using hpath⟩
  have hps : ps ≠ [] := by intro h; simp [h] at hkn
  have hts : ts ≠ [] := by intro h; simp [h] at hk
  have hp0 : 0 < ps.length := by omega
  have hlp : LAST ps = EL (PRE ps.length) (ps ++ [(p,q)]) := by
    rw [_root_.Aux.M15PartA.el_append_left ps [(p,q)] (PRE ps.length) (by unfold PRE; omega)]
    exact _root_.Aux.M15PartA.last_el ps hps
  have hls : LAST ts = EL (PRE ps.length) ts := by
    simpa only [hlt] using _root_.Aux.M15PartA.last_el ts hts
  have hep : EL ps.length (ps ++ [(p,q)]) = (p,q) := by
    have he := _root_.Aux.M15PartA.el_append_right ps [(p,q)] 0
    simpa only [Nat.add_zero,EL,HD] using he
  simpa only [← hlp,← hls,hep] using ho

/- HOL4: !rs pqs p q s dep. mg_sol_seq rs pqs
  /\ 0 < LENGTH rs
  /\ EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ LR_TYPE_SUBST s p = LR_TYPE_SUBST (LAST rs) (SND (LAST pqs))
  /\ wf_pqs [(p,q)]
  ==> sol_seq (rs++[s]) (pqs++[(p,q)]) -/
theorem mg_sol_ext_leq' :
    ∀ rs pqs p q s dep, mg_sol_seq rs pqs ∧ 0 < LENGTH rs ∧ EVERY (UNCURRY dep) pqs ∧ monotone dep ∧
      LR_TYPE_SUBST s p = LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs)) ∧ wf_pqs [(p, q)] →
      sol_seq (rs ++ [s]) (pqs ++ [(p, q)]) := by
  rintro rs ps p q s dep ⟨hmg, _, _, _, he, hw⟩
  apply sol_seq_APPEND_imp rs [s] ps [(p,q)]
  refine ⟨hmg.1, ⟨hw, rfl, ?_⟩, he.symm⟩
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  omega

/- HOL4: !rs pqs p q s dep. mg_sol_seq rs pqs
  /\ 0 < LENGTH rs
  /\ EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ LR_TYPE_SUBST s p = LR_TYPE_SUBST (LAST rs) (SND (LAST pqs))
  /\ wf_pqs [(p,q)]
  ==> mg_sol_seq (rs++[s]) (pqs++[(p,q)]) -/
theorem mg_sol_ext_leq :
    ∀ rs pqs p q s dep, mg_sol_seq rs pqs ∧ 0 < LENGTH rs ∧ EVERY (UNCURRY dep) pqs ∧ monotone dep ∧
      LR_TYPE_SUBST s p = LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs)) ∧ wf_pqs [(p, q)] →
      mg_sol_seq (rs ++ [s]) (pqs ++ [(p, q)]) := by
  intro rs ps p q s dep h
  have hsol := mg_sol_ext_leq' rs ps p q s dep h
  rcases h with ⟨hr,hn,hd,hm,hs,hw⟩
  refine ⟨hsol,?_⟩
  intro ts ht
  let n := rs.length
  have hn' : 0 < n := hn
  have hps : ps.length = n := hr.1.2.1.symm
  have hts : ts.length = n+1 := by simpa [hps] using ht.2.1
  have htake : TAKE n (ps ++ [(p,q)]) = ps := by simp [TAKE,← hps]
  have htpre : sol_seq (TAKE n ts) ps := by
    simpa only [htake] using sol_seq_TAKE ts (ps ++ [(p,q)]) n
      ⟨ht, by change n ≤ ts.length; omega⟩
  obtain ⟨es,hlen,hfac⟩ := hr.2 (TAKE n ts) htpre
  have hes : es.length = n := hlen
  have hfac' := sol_mon_prop rs (TAKE n ts) ps dep es ⟨htpre,hd,hm,hr.1,hlen,hfac⟩
  let e := EL (n-1) es
  have hprev : n-1 < n := by omega
  have hrs : rs ≠ [] := by
    intro h
    have hz : rs.length = 0 := by rw [h]; rfl
    omega
  have hpn : ps ≠ [] := by
    intro h
    have hz : ps.length = 0 := by rw [h]; rfl
    omega
  have hlastR : LAST rs = EL (n-1) rs := _root_.Aux.M15PartA.last_el rs hrs
  have hlastP : LAST ps = EL (n-1) ps := by simpa only [hps] using _root_.Aux.M15PartA.last_el ps hpn
  have hep : EL n (ps ++ [(p,q)]) = (p,q) := by
    have hh := _root_.Aux.M15PartA.el_append_right ps [(p,q)] 0
    simpa only [Nat.add_zero,hps,EL,HD] using hh
  have her : EL n (rs ++ [s]) = s := by
    have hh := _root_.Aux.M15PartA.el_append_right rs [s] 0
    simpa only [Nat.add_zero,EL,HD] using hh
  have hee : EL n (es ++ [e]) = e := by
    have hh := _root_.Aux.M15PartA.el_append_right es [e] 0
    simpa only [Nat.add_zero,hes,EL,HD] using hh
  have hnext := ht.2.2 (n-1) (by omega)
  have hnid : n-1+1 = n := by omega
  rw [hnid,hep,_root_.Aux.M15PartA.el_append_left ps [(p,q)] (n-1) (by omega)] at hnext
  have hwp := (sol_seq_is_const_or_type rs ps (n-1) ⟨hr.1,by change n-1 < ps.length; omega⟩).2
  have heq := (equal_ts_on_FV _ _ _ hwp).mp (hfac' (n-1) hprev)
  rw [_root_.Aux.M15PartA.el_take ts (n-1) n hprev] at heq
  have hlast : LR_TYPE_SUBST e (LR_TYPE_SUBST (LAST rs) (LAST ps).2) = LR_TYPE_SUBST (EL n ts) p := by
    rw [hlastR,hlastP]
    exact (LR_TYPE_SUBST_compose (EL (n-1) rs) e (EL (n-1) ps).2 hwp).trans (heq.trans hnext)
  refine ⟨es ++ [e],by simp [hes,n],?_⟩
  intro i hi
  by_cases hin : i < n
  · rw [_root_.Aux.M15PartA.el_append_left rs [s] i hin,
      _root_.Aux.M15PartA.el_append_left es [e] i (by omega),
      _root_.Aux.M15PartA.el_append_left ps [(p,q)] i (by omega)]
    simpa only [_root_.Aux.M15PartA.el_take ts i n hin] using hfac i hin
  · have hei : i = n := by change i < (rs ++ [s]).length at hi; simp only [List.length_append,List.length_cons,List.length_nil] at hi; omega
    subst i
    rw [her,hee,hep]
    apply (equal_ts_on_FV _ _ _ hw.1.1).mpr
    exact (LR_TYPE_SUBST_compose s e p hw.1.1).symm.trans
      ((congrArg (LR_TYPE_SUBST e) hs).trans hlast)

end holSyntaxCyclicity
namespace Aux.M15PartA
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar holSyntaxCyclicity

/-- The factors of a solution through another one agree on the variables of a later end node. -/
theorem factor_agree (rs ts es : List Subst) (ps : List (Node × Node)) (dep : Node → Node → Prop)
    (hr : sol_seq rs ps) (ht : sol_seq ts ps) (hd : EVERY (UNCURRY dep) ps) (hm : monotone dep)
    (hf : ∀ i, i < rs.length → equal_ts_on
      ((EL i rs).map (Prod.map (TYPE_SUBST (EL i es)) id) ++ EL i es) (EL i ts) (FV (EL i ps).1))
    (i j : Nat) (hij : i ≤ j) (hj : j < rs.length) :
    equal_ts_on (EL i es) (EL j es) (FV (LR_TYPE_SUBST (EL j rs) (EL j ps).2)) := by
  have hl : rs.length = ps.length := hr.2.1
  have hlt : ts.length = ps.length := ht.2.1
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact equal_ts_on_refl _ _
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      exact equal_ts_on_refl _ _
    have hold := ih (by omega) (by omega)
    have hw := sol_seq_is_const_or_type rs ps j ⟨hr, by change j < ps.length; omega⟩
    have hw' := sol_seq_is_const_or_type rs ps (j+1) ⟨hr, by change j+1 < ps.length; omega⟩
    have hq := equal_ts_on_subset _ _ _ _ ⟨hf j (by omega),
      FV_SND_SUBSET_FST dep ps j ⟨hd, hm, by change j < ps.length; omega⟩⟩
    have h1 : LR_TYPE_SUBST (EL j es) (LR_TYPE_SUBST (EL j rs) (EL j ps).2) =
        LR_TYPE_SUBST (EL j ts) (EL j ps).2 :=
      (LR_TYPE_SUBST_compose _ _ _ hw.2).trans ((equal_ts_on_FV _ _ _ hw.2).mp hq)
    have h2 : LR_TYPE_SUBST (EL (j+1) es) (LR_TYPE_SUBST (EL (j+1) rs) (EL (j+1) ps).1) =
        LR_TYPE_SUBST (EL (j+1) ts) (EL (j+1) ps).1 :=
      (LR_TYPE_SUBST_compose _ _ _ hw'.1).trans ((equal_ts_on_FV _ _ _ hw'.1).mp (hf (j+1) hj))
    have h3 : equal_ts_on (EL j es) (EL (j+1) es) (FV (LR_TYPE_SUBST (EL j rs) (EL j ps).2)) := by
      apply (equal_ts_on_FV _ _ _ (LR_TYPE_SUBST_type_preserving _ _ hw.2)).mpr
      rw [h1, ht.2.2 j (by omega), ← h2, ← hr.2.2 j hj]
    exact equal_ts_on_subset _ _ _ _ ⟨equal_ts_on_trans _ _ _ _ ⟨hold, h3⟩,
      sol_seq_FV_LR_TYPE_SUBST_SND_j_SND_i ps rs dep j (j+1)
        ⟨hm, hd, hr, by omega, by change j+1 < ps.length; omega⟩⟩

theorem mg_ext_geq (rs : List Subst) (ps : List (Node × Node)) (p q : Node) (ρ : Subst)
    (dep : Node → Node → Prop) (hr : mg_sol_seq rs ps) (hn : 0 < rs.length)
    (hd : EVERY (UNCURRY dep) ps) (hm : monotone dep)
    (hp : p = LR_TYPE_SUBST ρ (LR_TYPE_SUBST (EL (rs.length-1) rs) (EL (rs.length-1) ps).2))
    (hw : wf_pqs [(p, q)]) :
    ∃ r, mg_sol_seq (MAP (fun s => MAP (PAIR_MAP (TYPE_SUBST r) I) s ++ r) rs ++ [[]]) (ps ++ [(p, q)]) ∧
      equal_ts_on r ρ (FV (LR_TYPE_SUBST (EL (rs.length-1) rs) (EL (rs.length-1) ps).2)) := by
  have hl : rs.length = ps.length := hr.1.2.1
  generalize hnn : rs.length = n at *
  have hwn := sol_seq_is_const_or_type rs ps (n-1) ⟨hr.1, by change n-1 < ps.length; omega⟩
  let T := LR_TYPE_SUBST (EL (n-1) rs) (EL (n-1) ps).2
  have hwT : is_const_or_type T := LR_TYPE_SUBST_type_preserving _ _ hwn.2
  let R := FV (LR_TYPE_SUBST (EL 0 rs) (EL 0 ps).1)
  let S := FV T
  let C := FV p
  let σ := renn (holSyntaxRenaming.list_complement R S) (holSyntaxLib.LIST_UNION S C)
  have hσ : var_renaming σ := renn_var_renaming _ _
  let r := override S ρ σ
  have hrS : equal_ts_on r ρ S := fun x hx => override_in S ρ σ x hx
  have hrT : LR_TYPE_SUBST r T = p := ((equal_ts_on_FV _ _ _ hwT).mp hrS).trans hp.symm
  have hfresh : ∀ x, x ∈ R → x ∉ S → ∃ y, TYPE_SUBST r (Tyvar x) = Tyvar y ∧ y ∉ C ∧
      TYPE_SUBST (MAP SWAP σ) (Tyvar y) = Tyvar x := by
    intro x hx hxS
    obtain ⟨y, hy⟩ := var_renaming_TYPE_SUBST_Tyvar σ x _ ⟨hσ, rfl⟩
    refine ⟨y, (override_out S ρ σ x hxS).trans hy, ?_, ?_⟩
    · intro hyC
      have hxm : x ∈ holSyntaxRenaming.list_complement R S := (mem_filter _ _ x).mpr ⟨hx, hxS⟩
      have hmap : Tyvar y ∈ MAP (TYPE_SUBST σ ∘ Tyvar) (holSyntaxRenaming.list_complement R S) :=
        List.mem_map.mpr ⟨x, hxm, hy⟩
      refine _root_.Aux.M14PartA.null_inter_iff.mp
        (renn_disj_dom_img4 (holSyntaxRenaming.list_complement R S) (holSyntaxLib.LIST_UNION S C))
          (Tyvar y) hmap (List.mem_map_of_mem ?_)
      exact Aux.mem_union.mpr (Or.inr hyC)
    · rw [← hy]
      exact var_renaming_SWAP_id σ (Tyvar x) hσ
  let vs := MAP (fun s => MAP (PAIR_MAP (TYPE_SUBST r) I) s ++ r) rs
  have hvl : vs.length = n := by simp only [vs, MAP, List.length_map, hnn]
  have hvs : ∀ i, i < n → EL i vs = (EL i rs).map (Prod.map (TYPE_SUBST r) id) ++ r := by
    intro i hi
    exact el_map _ rs i (by omega)
  have hvsol : sol_seq vs ps := sol_seq_TYPE_SUBST rs ps r hr.1
  have hvne : vs ≠ [] := by intro h; rw [h] at hvl; simp at hvl; omega
  have hpne : ps ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
  have hlastV : LAST vs = EL (n-1) vs := by rw [last_el vs hvne, hvl]
  have hlastP : LAST ps = EL (n-1) ps := by rw [last_el ps hpne, ← hl]
  have hsol : sol_seq (vs ++ [[]]) (ps ++ [(p,q)]) := by
    apply sol_seq_APPEND_imp vs [[]] ps [(p,q)]
    refine ⟨hvsol, ⟨hw, rfl, by intro i hi; simp at hi⟩, ?_⟩
    rw [hlastV, hlastP, hvs _ (by omega)]
    change _ = LR_TYPE_SUBST [] p
    rw [LR_TYPE_SUBST_NIL p hw.1.1, ← hrT]
    exact (LR_TYPE_SUBST_compose _ _ _ hwn.2).symm
  refine ⟨r, ⟨hsol, ?_⟩, hrS⟩
  intro ts ht
  have hts : ts.length = n+1 := by
    have h := ht.2.1
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    omega
  have htake : TAKE n (ps ++ [(p,q)]) = ps := by simp [TAKE, hl]
  have htpre : sol_seq (TAKE n ts) ps := by
    simpa only [htake] using sol_seq_TAKE ts (ps ++ [(p,q)]) n ⟨ht, by change n ≤ ts.length; omega⟩
  obtain ⟨es, hes, hfac⟩ := hr.2 (TAKE n ts) htpre
  have hagree := factor_agree rs (TAKE n ts) es ps dep hr.1 htpre hd hm hfac
  have hep : EL n (ps ++ [(p,q)]) = (p,q) := by
    have hh := el_append_right ps [(p,q)] 0
    simpa only [Nat.add_zero, ← hl, EL, HD] using hh
  have hev : EL n (vs ++ [[]]) = [] := by
    have hh := el_append_right vs [[]] 0
    simpa only [Nat.add_zero, hvl, EL, HD] using hh
  let t := EL n ts
  -- `t ∘ ρ` agrees with the last factor on `S`
  have hend : equal_ts_on (ρ.map (Prod.map (TYPE_SUBST t) id) ++ t) (EL (n-1) es) S := by
    apply (equal_ts_on_FV _ _ _ hwT).mpr
    have h1 : LR_TYPE_SUBST t (LR_TYPE_SUBST ρ T) = LR_TYPE_SUBST t p := by rw [hp]
    have hnext := ht.2.2 (n-1) (by omega)
    rw [show n-1+1 = n by omega, hep, el_append_left ps [(p,q)] (n-1) (by omega)] at hnext
    have hq := equal_ts_on_subset _ _ _ _ ⟨hfac (n-1) (by omega),
      FV_SND_SUBSET_FST dep ps (n-1) ⟨hd, hm, by change n-1 < ps.length; omega⟩⟩
    have h2 := (LR_TYPE_SUBST_compose (EL (n-1) rs) (EL (n-1) es) _ hwn.2).trans
      ((equal_ts_on_FV _ _ _ hwn.2).mp hq)
    rw [el_take ts (n-1) n (by omega)] at h2
    exact (LR_TYPE_SUBST_compose ρ t T hwT).symm.trans (h1.trans (hnext.symm.trans h2.symm))
  have hgoal : ∀ i, i < n+1 → ∃ e : Subst, equal_ts_on
      ((EL i (vs ++ [[]])).map (Prod.map (TYPE_SUBST e) id) ++ e) (EL i ts)
        (FV (EL i (ps ++ [(p,q)])).1) := by
    intro i hi
    by_cases hin : i < n
    · let u : Subst := (MAP SWAP σ).map (Prod.map (TYPE_SUBST (EL i es)) id) ++ EL i es
      let e := override C t u
      have hcore : ∀ x, x ∈ R →
          TYPE_SUBST e (TYPE_SUBST r (Tyvar x)) = TYPE_SUBST (EL i es) (Tyvar x) := by
        intro x hx
        by_cases hxS : x ∈ S
        · rw [hrS x hxS]
          have hsub : equal_ts_on e t (tyvars (TYPE_SUBST ρ (Tyvar x))) := by
            intro y hy
            apply override_in C t u y
            have hyC : LIST_TO_SET (FV (LR_TYPE_SUBST ρ T)) y := by
              rw [LR_FV T ρ hwT]
              exact ⟨x, hxS, hy⟩
            change y ∈ FV p
            rw [hp]
            exact hyC
          rw [(equal_ts_on_tyvars _ _ _).mp hsub, TYPE_SUBST_compose]
          exact (hend x hxS).trans (hagree i (n-1) (by omega) (by omega) x hxS).symm
        · obtain ⟨y, hy, hyC, hback⟩ := hfresh x hx hxS
          rw [hy]
          change TYPE_SUBST (override C t u) (Tyvar y) = _
          rw [override_out C t u y hyC, ← TYPE_SUBST_compose, hback]
      refine ⟨e, ?_⟩
      rw [el_append_left vs [[]] i (by omega), el_append_left ps [(p,q)] i (by omega), hvs i hin]
      have hwi := sol_seq_is_const_or_type rs ps i ⟨hr.1, by change i < ps.length; omega⟩
      intro x hx
      rw [← TYPE_SUBST_compose, ← TYPE_SUBST_compose]
      have hfx := hfac i (by omega) x hx
      rw [← TYPE_SUBST_compose, el_take ts i n hin] at hfx
      rw [← hfx, TYPE_SUBST_compose]
      apply (equal_ts_on_tyvars _ _ _).mp
      intro y hy
      rw [← TYPE_SUBST_compose]
      apply hcore y
      apply sol_seq_FV_LR_TYPE_SUBST_FST_j_FST_i ps rs dep 0 i
        ⟨hm, hd, hr.1, Nat.zero_le _, by change i < ps.length; omega⟩ y
      rw [LR_FV _ _ hwi.1]
      exact ⟨x, hx, hy⟩
    · have he : i = n := by omega
      subst i
      rw [hev]
      exact ⟨t, equal_ts_on_refl _ _⟩
  obtain ⟨fs, hfl, hfs⟩ := choose_prefix _ (n+1) hgoal
  have hlen : (vs ++ [[]]).length = n+1 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hvl]
  exact ⟨fs, hfl.trans hlen.symm, fun i hi => hfs i (by
    change i < (vs ++ [[]]).length at hi
    omega)⟩

end Aux.M15PartA
namespace holSyntaxCyclicity
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar

/- HOL4: !rs pqs p q ρ' dep. (mg_sol_seq rs pqs
  /\ 0 < LENGTH rs
  /\ EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ EVERY (λx. MEM (SND x) (MAP Tyvar (FV (LR_TYPE_SUBST (EL (PRE (LENGTH rs)) rs) (SND (EL (PRE (LENGTH pqs)) pqs)))))) ρ'
  /\ p = LR_TYPE_SUBST ρ' (LR_TYPE_SUBST (EL (PRE (LENGTH rs)) rs) (SND (EL (PRE (LENGTH pqs)) pqs)))
  /\ wf_pqs [(p,q)])
  ==> ?r. mg_sol_seq ((MAP (λs. MAP (TYPE_SUBST r ## I) s ++ r) rs)++[[]]) (pqs++[(p,q)])
    /\ equal_ts_on r ρ' (FV (LR_TYPE_SUBST (EL (PRE (LENGTH rs)) rs) (SND (EL (PRE (LENGTH pqs)) pqs)))) -/
theorem mg_sol_ext_geq' :
    ∀ rs pqs p q ρ' dep, (mg_sol_seq rs pqs ∧ 0 < LENGTH rs ∧ EVERY (UNCURRY dep) pqs ∧ monotone dep ∧
        EVERY (fun x => MEM (Prod.snd x)
          (MAP Tyvar (FV (LR_TYPE_SUBST (EL (PRE (LENGTH rs)) rs) (Prod.snd (EL (PRE (LENGTH pqs)) pqs))))))
      ρ' ∧
      p = LR_TYPE_SUBST ρ' (LR_TYPE_SUBST (EL (PRE (LENGTH rs)) rs) (Prod.snd (EL (PRE (LENGTH pqs)) pqs))) ∧
      wf_pqs [(p, q)]) →
    ∃ r, mg_sol_seq ((MAP (fun s => MAP (PAIR_MAP (TYPE_SUBST r) I) s ++ r) rs) ++ [[]]) (pqs ++ [(p, q)]) ∧
      equal_ts_on r ρ' (FV (LR_TYPE_SUBST (EL (PRE (LENGTH rs)) rs) (Prod.snd (EL (PRE (LENGTH pqs)) pqs)))) := by
  rintro rs ps p q ρ dep ⟨hr, hn, hd, hm, _, hp, hw⟩
  have hl : rs.length = ps.length := hr.1.2.1
  have he : PRE (LENGTH ps) = rs.length-1 := by
    change ps.length-1 = rs.length-1
    rw [hl]
  rw [he] at hp ⊢
  exact _root_.Aux.M15PartA.mg_ext_geq rs ps p q ρ dep hr hn hd hm hp hw

/- HOL4: !rs pqs p q s dep. mg_sol_seq rs pqs
  /\ 0 < LENGTH rs
  /\ EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ p = LR_TYPE_SUBST s (LR_TYPE_SUBST (LAST rs) (SND (LAST pqs)))
  /\ wf_pqs [(p,q)]
  ==> ?r. mg_sol_seq ((MAP (λs. MAP (TYPE_SUBST r ## I) s ++ r) rs)++[[]]) (pqs++[(p,q)])
    /\ equal_ts_on r s (FV (LR_TYPE_SUBST (LAST rs) (SND (LAST pqs)))) -/
theorem mg_sol_ext_geq :
    ∀ rs pqs p q s dep, mg_sol_seq rs pqs ∧ 0 < LENGTH rs ∧ EVERY (UNCURRY dep) pqs ∧ monotone dep ∧
      p = LR_TYPE_SUBST s (LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs))) ∧ wf_pqs [(p, q)] →
      ∃ r, mg_sol_seq (MAP (fun s => MAP (PAIR_MAP (TYPE_SUBST r) I) s ++ r) rs ++ [[]]) (pqs ++ [(p, q)]) ∧
      equal_ts_on r s (FV (LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs)))) := by
  rintro rs ps p q s dep ⟨hr,hn,hd,hm,he,hw⟩
  have hrl : rs.length = ps.length := hr.1.2.1
  have hrs : rs ≠ [] := by intro h; simp [h] at hn
  have hps : ps ≠ [] := by
    intro h
    have hp0 : ps.length = 0 := by rw [h]; rfl
    change 0 < rs.length at hn
    omega
  have hwr := (_root_.Aux.M15PartA.every_mem _ _).mp hr.1.1 (LAST ps)
    (_root_.Aux.M15PartA.last_mem ps hps)
  have hwt := LR_TYPE_SUBST_type_preserving (LAST ps).2 (LAST rs) hwr.2
  obtain ⟨s',hs',_,hdom⟩ := LR_TYPE_SUBST_wlog_eq' _ s hwt
  have he' : p = LR_TYPE_SUBST s' (LR_TYPE_SUBST (LAST rs) (LAST ps).2) := he.trans hs'
  have hlastR : LAST rs = EL (PRE (LENGTH rs)) rs := _root_.Aux.M15PartA.last_el rs hrs
  have hlastP : LAST ps = EL (PRE (LENGTH ps)) ps := _root_.Aux.M15PartA.last_el ps hps
  obtain ⟨r,hr',heq⟩ := mg_sol_ext_geq' rs ps p q s' dep
    ⟨hr,hn,hd,hm,by simpa only [← hlastR,← hlastP] using hdom,
      by simpa only [← hlastR,← hlastP] using he',hw⟩
  refine ⟨r,hr',equal_ts_on_trans r s' s _ ⟨?_,?_⟩⟩
  · simpa only [← hlastR,← hlastP] using heq
  · exact (equal_ts_on_FV _ _ _ hwt).mpr hs'.symm

/- HOL4: !e p. is_const_or_type p /\ var_renaming e
  ==> type_size_LR (LR_TYPE_SUBST e p) = type_size_LR p -/
theorem var_renaming_type_size_LR :
    ∀ e p, is_const_or_type p ∧ var_renaming e → type_size_LR (LR_TYPE_SUBST e p) = type_size_LR p := by
  intro e p ⟨hp, he⟩
  cases p with
  | inl t => exact var_renaming_type_size e t he
  | inr t =>
    cases t <;> simp_all only [is_const_or_type]
    simpa only [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, type_size_LR] using var_renaming_type_size e _ he

/- HOL4: !t s. is_const_or_type t ==> type_size_LR t <= type_size_LR (LR_TYPE_SUBST s t) -/
theorem type_size_LR_TYPE_SUBST :
    ∀ t s, is_const_or_type t → type_size_LR t ≤ type_size_LR (LR_TYPE_SUBST s t) := by
  intro t s ht
  cases t with
  | inl t => exact type_size_TYPE_SUBST t s
  | inr t =>
    cases t <;> simp_all only [is_const_or_type]
    simpa only [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, type_size_LR] using type_size_TYPE_SUBST _ s

/- HOL4: !s' s p. equiv_ts_on s s' (FV p) /\ is_const_or_type p
    ==> type_size_LR (LR_TYPE_SUBST s p) = type_size_LR (LR_TYPE_SUBST s' p) -/
theorem equiv_ts_on_FV_type_size :
    ∀ s' s p, equiv_ts_on s s' (FV p) ∧ is_const_or_type p →
      type_size_LR (LR_TYPE_SUBST s p) = type_size_LR (LR_TYPE_SUBST s' p) := by
  rintro s' s p ⟨h, hp⟩
  obtain ⟨e, he, hh⟩ := (equiv_ts_on_FV _ _ _ hp).mp h
  rw [hh, var_renaming_type_size_LR e _ ⟨LR_TYPE_SUBST_type_preserving p s' hp, he⟩]

/- HOL4: !t t'. is_instance_LR t t' /\ ~(is_instance_LR t' t)
  ==> sol_seq_measure t t' -/
theorem is_instance_LR_NOT_is_instance_LR :
    ∀ t t', is_instance_LR t t' ∧ ¬ (is_instance_LR t' t) → sol_seq_measure t t' := by
  rintro p q ⟨hi, hn⟩
  obtain ⟨hq, hp, s, rfl⟩ := (is_instance_LR_eq q p).mp hi
  rcases _root_.Aux.M15PartA.node_cases p hp with ⟨t, rfl⟩ | ⟨c, t, rfl⟩
  all_goals
    have hn' : ¬ overloading_holSyntax.is_instance (TYPE_SUBST s t) t := by
      simpa [is_instance_LR, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT] using hn
    have hh := is_instance_NOT_is_instance_imp' t (TYPE_SUBST s t) ⟨⟨s, rfl⟩, hn'⟩
    have hc := (CARD_LIST_TO_SET_ALL_DISTINCT_eq (tyvars t)).mpr (tyvars_ALL_DISTINCT t)
    have hc' := (CARD_LIST_TO_SET_ALL_DISTINCT_eq (tyvars (TYPE_SUBST s t))).mpr (tyvars_ALL_DISTINCT _)
    rw [hc, hc'] at hh
    simpa [sol_seq_measure, LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT,
      type_size_LR, FV, tvars] using And.intro (type_size_TYPE_SUBST t s) hh

/- HOL4: EVERY (λx. f x <= g x) xs
  /\ SUM (MAP f xs) < SUM (MAP g xs)
  ==> EXISTS (λx. f x < g x) xs -/
theorem SUM_MAP_same_LESS_eq {α : Type} [Nonempty α] (f g : α → Nat) (xs : List α) :
    EVERY (fun x => f x ≤ g x) xs ∧ SUM (MAP f xs) < SUM (MAP g xs) → EXISTS (fun x => f x < g x) xs := by
  induction xs with
  | nil => simp [SUM]
  | cons x xs ih =>
    rintro ⟨⟨hx, ht⟩, hs⟩
    change f x < g x ∨ EXISTS (fun x => f x < g x) xs
    by_cases h : f x < g x
    · exact .inl h
    · apply Or.inr
      apply ih ⟨ht, ?_⟩
      change SUM (xs.map f) < SUM (xs.map g)
      simp only [MAP, List.map_cons, SUM] at hs
      omega

/- HOL4: !t s. type_size' t < type_size' (TYPE_SUBST s t)
  <=> (?m. MEM m (tyvars t) /\ type_size' (Tyvar m) < type_size' (TYPE_SUBST s (Tyvar m))) -/
theorem type_size_TYPE_SUBST_LESS'' :
    ∀ t s, type_size' t < type_size' (TYPE_SUBST s t) ↔
      ∃ m, MEM m (tyvars t) ∧ type_size' (Tyvar m) < type_size' (TYPE_SUBST s (Tyvar m)) := by
  intro t s
  induction t using _root_.Aux.M14PartA.tyInd with
  | var a => simp [tyvars, MEM]
  | app n ts ih =>
    have hl : type1_size' ts < type1_size' (MAP (TYPE_SUBST s) ts) ↔
        ∃ t, MEM t ts ∧ type_size' t < type_size' (TYPE_SUBST s t) := by
      clear ih
      induction ts with
      | nil => simp [MAP, type1_size', MEM]
      | cons a ts iht =>
        have ha := type_size_TYPE_SUBST a s
        have hb := type_size_TYPE_SUBST (Tyapp n ts) s
        simp only [TYPE_SUBST, type_size', Nat.add_le_add_iff_left, MAP] at hb
        simp only [MAP] at iht
        simp only [MAP, List.map_cons, type1_size', MEM, List.mem_cons]
        constructor
        · intro h
          by_cases he : type_size' a < type_size' (TYPE_SUBST s a)
          · exact ⟨a, Or.inl rfl, he⟩
          · obtain ⟨v, hv, hh⟩ := iht.mp (by omega)
            exact ⟨v, Or.inr hv, hh⟩
        · rintro ⟨v, hv, hh⟩
          rcases hv with rfl | hv
          · omega
          · have := iht.mpr ⟨v, hv, hh⟩; omega
    rw [TYPE_SUBST, type_size', type_size', Nat.add_lt_add_iff_left, hl]
    constructor
    · rintro ⟨v, hv, hh⟩
      obtain ⟨a, ha, he⟩ := (ih v hv).mp hh
      exact ⟨a, overloading_holSyntaxExtra.Aux.mem_app.mpr ⟨v, hv, ha⟩, he⟩
    · rintro ⟨a, ha, he⟩
      obtain ⟨v, hv, hm⟩ := overloading_holSyntaxExtra.Aux.mem_app.mp ha
      exact ⟨v, hv, (ih v hv).mpr ⟨a, hm, he⟩⟩

/- HOL4: !t s. is_const_or_type t ==>
  (type_size_LR t < type_size_LR (LR_TYPE_SUBST s t)
  <=> (?m. MEM m (FV t) /\ type_size' (Tyvar m) < type_size' (TYPE_SUBST s (Tyvar m)))) -/
theorem type_size_LR_TYPE_SUBST_LESS :
    ∀ t s, is_const_or_type t → (type_size_LR t < type_size_LR (LR_TYPE_SUBST s t) ↔
        ∃ m, MEM m (FV t) ∧ type_size' (Tyvar m) < type_size' (TYPE_SUBST s (Tyvar m))) := by
  intro p s hp
  rcases _root_.Aux.M15PartA.node_cases p hp with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    simpa [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, FV, tvars, type_size_LR]
      using type_size_TYPE_SUBST_LESS'' t s

/- HOL4: !t t' s. type_size' t < type_size' (TYPE_SUBST s t)
  /\ set (tyvars t) ⊆ set (tyvars t')
  ==> type_size' t' < type_size' (TYPE_SUBST s t') -/
theorem type_size_tyvars :
    ∀ t t' s, type_size' t < type_size' (TYPE_SUBST s t) ∧
      SUBSET (LIST_TO_SET (tyvars t)) (LIST_TO_SET (tyvars t')) → type_size' t' < type_size' (TYPE_SUBST s t') := by
  rintro t t' s ⟨h, hs⟩
  obtain ⟨m, hm, he⟩ := (type_size_TYPE_SUBST_LESS'' t s).mp h
  exact (type_size_TYPE_SUBST_LESS'' t' s).mpr ⟨m, hs m hm, he⟩

/- HOL4: !t t' s. is_const_or_type t /\ is_const_or_type t'
  /\ type_size_LR t < type_size_LR (LR_TYPE_SUBST s t)
  /\ set (FV t) ⊆ set (FV t')
  ==> type_size_LR t' < type_size_LR (LR_TYPE_SUBST s t') -/
theorem type_size_LR_FV :
    ∀ t t' s, is_const_or_type t ∧ is_const_or_type t' ∧ type_size_LR t < type_size_LR (LR_TYPE_SUBST s t) ∧
      SUBSET (LIST_TO_SET (FV t)) (LIST_TO_SET (FV t')) → type_size_LR t' < type_size_LR (LR_TYPE_SUBST s t') := by
  rintro t t' s ⟨ht, ht', h, hs⟩
  obtain ⟨m, hm, he⟩ := (type_size_LR_TYPE_SUBST_LESS t s ht).mp h
  exact (type_size_LR_TYPE_SUBST_LESS t' s ht').mpr ⟨m, hs m hm, he⟩

/- HOL4: !t. is_const_or_type t
  ==> ALL_DISTINCT (FV t) -/
theorem FV_ALL_DISTINCT :
    ∀ t, is_const_or_type t → ALL_DISTINCT (FV t) := by
  intro t ht
  cases t with
  | inl t => exact tyvars_ALL_DISTINCT t
  | inr t => cases t <;> simp_all only [is_const_or_type]; exact tyvars_ALL_DISTINCT _

/- HOL4: !p s. is_const_or_type p ==>
  set (FV $ LR_TYPE_SUBST s p) = {v | ?x. MEM x (FV p) /\ MEM v (tyvars (TYPE_SUBST s (Tyvar x))) } -/
theorem FV_LR_TYPE_SUBST :
    ∀ p s, is_const_or_type p →
      LIST_TO_SET (FV (LR_TYPE_SUBST s p)) =
        (fun v => ∃ x, MEM x (FV p) ∧ MEM v (tyvars (TYPE_SUBST s (Tyvar x)))) := by
  intro p s hp
  rcases _root_.Aux.M15PartA.node_cases p hp with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    simpa [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, FV, tvars, TYPE_SUBST]
      using tyvars_TYPE_SUBST t s

/- HOL4: !rs pqs q ρ' dep.
  let qn = SND (EL (PRE (LENGTH pqs)) pqs) ;
      rn_qn = LR_TYPE_SUBST (EL (PRE (LENGTH rs)) rs) qn ;
      p = LR_TYPE_SUBST ρ' rn_qn
  in
    mg_sol_seq rs pqs
    /\ 0 < LENGTH rs
    /\ EVERY (UNCURRY dep) pqs
    /\ monotone dep
    /\ wf_pqs [(p,q)]
    ==> ?rs'.
      mg_sol_seq rs' pqs
      /\ LR_TYPE_SUBST (EL (PRE (LENGTH rs)) rs) (SND (EL (PRE (LENGTH pqs)) pqs))
        = LR_TYPE_SUBST (EL (PRE (LENGTH rs')) rs') (SND (EL (PRE (LENGTH pqs)) pqs))
      /\ let r' = FV (LR_TYPE_SUBST (EL 0 rs') (FST $ EL 0 pqs)) ;
          s' = FV (LR_TYPE_SUBST (EL (PRE $ LENGTH rs') rs') (SND $ EL (PRE $ LENGTH pqs) pqs)) ;
          c' = FV (LR_TYPE_SUBST ρ' $ LR_TYPE_SUBST (EL (PRE $ LENGTH rs') rs') (SND $ EL (PRE $ LENGTH pqs) pqs))
         in NULL $ list_inter (list_complement r' s') (LIST_UNION s' c') -/
theorem mg_sol_ext_geq_tyvars_p0 :
    ∀ (rs : List Subst) (pqs : List (Node × Node)) q ρ' dep,
      let qn := Prod.snd (EL (PRE (LENGTH pqs)) pqs)
      let rn_qn := LR_TYPE_SUBST (EL (PRE (LENGTH rs)) rs) qn
      let p := LR_TYPE_SUBST ρ' rn_qn
      mg_sol_seq rs pqs ∧ 0 < LENGTH rs ∧ EVERY (UNCURRY dep) pqs ∧ monotone dep ∧
        wf_pqs [(p, q)] →
      ∃ rs', mg_sol_seq rs' pqs ∧
        LR_TYPE_SUBST (EL (PRE (LENGTH rs)) rs) (Prod.snd (EL (PRE (LENGTH pqs)) pqs)) =
          LR_TYPE_SUBST (EL (PRE (LENGTH rs')) rs') (Prod.snd (EL (PRE (LENGTH pqs)) pqs)) ∧
        (let r' := FV (LR_TYPE_SUBST (EL 0 rs') (Prod.fst (EL 0 pqs)))
         let s' := FV (LR_TYPE_SUBST (EL (PRE (LENGTH rs')) rs')
           (Prod.snd (EL (PRE (LENGTH pqs)) pqs)))
         let c' := FV (LR_TYPE_SUBST ρ' (LR_TYPE_SUBST (EL (PRE (LENGTH rs')) rs')
           (Prod.snd (EL (PRE (LENGTH pqs)) pqs))))
         NULL (list_inter (holSyntaxRenaming.list_complement r' s') (holSyntaxLib.LIST_UNION s' c'))) := by
  intro rs ps q ρ dep
  dsimp only
  rintro ⟨hr, hn, hd, hm, _⟩
  have hl : rs.length = ps.length := hr.1.2.1
  have hn' : 0 < rs.length := hn
  have hp0 := (sol_seq_is_const_or_type rs ps 0 ⟨hr.1, by change 0 < ps.length; omega⟩).1
  have hpn := (sol_seq_is_const_or_type rs ps (rs.length-1)
    ⟨hr.1, by change rs.length-1 < ps.length; omega⟩).2
  let a := LR_TYPE_SUBST (EL 0 rs) (EL 0 ps).1
  let b := LR_TYPE_SUBST (EL (rs.length-1) rs) (EL (ps.length-1) ps).2
  have hwa : is_const_or_type a := LR_TYPE_SUBST_type_preserving _ _ hp0
  have hwb : is_const_or_type b := by
    apply LR_TYPE_SUBST_type_preserving
    simpa only [hl] using hpn
  let R := FV a
  let S := FV b
  let C := FV (LR_TYPE_SUBST ρ b)
  let σ := renn (holSyntaxRenaming.list_complement R S) (holSyntaxLib.LIST_UNION S C)
  have hσ : var_renaming σ := renn_var_renaming _ _
  have hfix : LR_TYPE_SUBST σ b = b :=
    renn_ID_LR_TYPE_SUBST R S C b ⟨hwb,
      (_root_.Aux.M15PartA.every_mem _ _).mpr (fun _ hx => hx)⟩
  let ts := MAP (fun s => MAP (PAIR_MAP (TYPE_SUBST σ) I) s ++ σ) rs
  have hts : ts.length = rs.length := by simp only [ts, MAP, List.length_map]
  have hcomp (i : Nat) (hi : i < rs.length) (x : Node) (hx : is_const_or_type x) :
      LR_TYPE_SUBST (EL i ts) x = LR_TYPE_SUBST σ (LR_TYPE_SUBST (EL i rs) x) := by
    rw [_root_.Aux.M15PartA.el_map _ rs i hi]
    exact (LR_TYPE_SUBST_compose _ _ _ hx).symm
  have hend : b = LR_TYPE_SUBST (EL (PRE (LENGTH ts)) ts) (EL (PRE (LENGTH ps)) ps).2 := by
    rw [show PRE (LENGTH ts) = rs.length-1 by change ts.length-1 = _; rw [hts]]
    rw [hcomp _ (by omega)]
    · exact hfix.symm
    · simpa only [hl] using hpn
  have hstart : LR_TYPE_SUBST (EL 0 ts) (EL 0 ps).1 = LR_TYPE_SUBST σ a := hcomp 0 hn' _ hp0
  refine ⟨ts, mg_sol_seq_var_renaming rs ps σ ⟨hr, hσ⟩, hend, ?_⟩
  dsimp only
  rw [← hend, hstart]
  apply _root_.Aux.M14PartA.null_inter_iff.mpr
  intro x hx hxc
  obtain ⟨hx, hxs⟩ := (_root_.Aux.M15PartA.mem_filter _ _ x).mp hx
  change x ∈ FV (LR_TYPE_SUBST σ a) at hx
  change x ∉ S at hxs
  have hx' : LIST_TO_SET (FV (LR_TYPE_SUBST σ a)) x := hx
  rw [FV_LR_TYPE_SUBST a σ hwa] at hx'
  obtain ⟨y, hy, hyx⟩ := hx'
  obtain ⟨z, hz⟩ := var_renaming_TYPE_SUBST_Tyvar σ y _ ⟨hσ, rfl⟩
  have hzx : x = z := by simpa only [hz, tyvars, MEM, List.mem_singleton] using hyx
  subst z
  have hys : y ∉ S := by
    intro hys
    have hlocal := (equal_ts_on_FV σ [] b hwb).mpr (hfix.trans (LR_TYPE_SUBST_NIL b hwb).symm)
    have hyid := hlocal y hys
    rw [hz, TYPE_SUBST_NIL] at hyid
    exact hxs ((type.Tyvar.inj hyid).symm ▸ hys)
  have hym : y ∈ holSyntaxRenaming.list_complement R S :=
    (_root_.Aux.M15PartA.mem_filter _ _ y).mpr ⟨hy, hys⟩
  have hmap : Tyvar x ∈ MAP (TYPE_SUBST σ ∘ Tyvar) (holSyntaxRenaming.list_complement R S) :=
    List.mem_map.mpr ⟨y, hym, hz⟩
  exact _root_.Aux.M14PartA.null_inter_iff.mp
    (renn_disj_dom_img4 (holSyntaxRenaming.list_complement R S) (holSyntaxLib.LIST_UNION S C))
      (Tyvar x) hmap (List.mem_map_of_mem hxc)

/- HOL4: !p s.  is_const_or_type p
  /\ var_renaming s
  ==> LENGTH (FV (LR_TYPE_SUBST s p)) = LENGTH (FV p) -/
theorem var_renaming_FV_LENGTH :
    ∀ p s, is_const_or_type p ∧ var_renaming s → LENGTH (FV (LR_TYPE_SUBST s p)) = LENGTH (FV p) := by
  rintro p s ⟨hp, hs⟩
  have hi : ∀ x y, TYPE_SUBST s x = TYPE_SUBST s y ↔ x = y := by
    intro x y
    constructor
    · intro h
      have hh := congrArg (TYPE_SUBST (MAP SWAP s)) h
      simpa only [var_renaming_SWAP_id s x hs, var_renaming_SWAP_id s y hs] using hh
    · exact congrArg _
  have ht : ∀ x y : mlstring, Tyvar x = Tyvar y ↔ x = y := fun _ _ => ⟨type.Tyvar.inj, congrArg Tyvar⟩
  have hd := (ALL_DISTINCT_MAP_inj (FV p) Tyvar ht).mp (FV_ALL_DISTINCT p hp)
  have hd' := (ALL_DISTINCT_MAP_inj _ (TYPE_SUBST s) hi).mp hd
  have hq := LR_TYPE_SUBST_type_preserving p s hp
  have hd'' := (ALL_DISTINCT_MAP_inj (FV (LR_TYPE_SUBST s p)) Tyvar ht).mp (FV_ALL_DISTINCT _ hq)
  have he := var_renaming_FV_comm s p ⟨hp, hs⟩
  have hh := (List.perm_ext_iff_of_nodup (_root_.Aux.M14PartA.adNodup.mp hd')
    (_root_.Aux.M14PartA.adNodup.mp hd'')).mpr (fun x => Iff.of_eq (congrFun he x))
  have hl := hh.length_eq
  simpa using hl.symm

/- HOL4: !s p p'. var_renaming s /\ is_const_or_type p
  /\ sol_seq_measure (LR_TYPE_SUBST s p) p'
  ==> sol_seq_measure p p' -/
theorem var_renaming_sol_seq_measure :
    ∀ s p p', var_renaming s ∧ is_const_or_type p ∧ sol_seq_measure (LR_TYPE_SUBST s p) p' →
      sol_seq_measure p p' := by
  rintro s p p' ⟨hs, hp, hm⟩
  simpa only [sol_seq_measure, var_renaming_type_size_LR s p ⟨hp, hs⟩,
    var_renaming_FV_LENGTH p s ⟨hp, hs⟩] using hm

/- HOL4: !s p p'. var_renaming s /\ is_const_or_type p'
  /\ sol_seq_measure p p'
  ==> sol_seq_measure p (LR_TYPE_SUBST s p') -/
theorem var_renaming_sol_seq_measure' :
    ∀ s p p', var_renaming s ∧ is_const_or_type p' ∧ sol_seq_measure p p' →
      sol_seq_measure p (LR_TYPE_SUBST s p') := by
  rintro s p p' ⟨hs, hp, hm⟩
  simpa only [sol_seq_measure, var_renaming_type_size_LR s p' ⟨hp, hs⟩,
    var_renaming_FV_LENGTH p' s ⟨hp, hs⟩] using hm

/- HOL4: !rs pqs s. mg_sol_seq rs pqs /\ var_renaming s
  ==> mg_sol_seq (MAP (λx. MAP (TYPE_SUBST s ## I) x ++ s) rs) pqs -/
theorem mg_sol_seq_var_renaming_3384 :
    ∀ rs pqs s, mg_sol_seq rs pqs ∧ var_renaming s →
      mg_sol_seq (MAP (fun x => MAP (PAIR_MAP (TYPE_SUBST s) I) x ++ s) rs) pqs := by
  exact mg_sol_seq_var_renaming

/- HOL4: !rs rs' pqs dep. sol_seq rs pqs
  /\ monotone dep
  /\ EVERY (UNCURRY dep) pqs
  /\ (!i. i < LENGTH pqs ==> equal_ts_on (EL i rs) (EL i rs') (FV (FST (EL i pqs))))
  /\ LENGTH rs' = LENGTH pqs
  ==> sol_seq rs' pqs -/
theorem sol_seq_equal_ts_on :
    ∀ rs rs' pqs dep, sol_seq rs pqs ∧ monotone dep ∧ EVERY (UNCURRY dep) pqs ∧ (∀ i, i < LENGTH pqs →
        equal_ts_on (EL i rs) (EL i rs') (FV (Prod.fst (EL i pqs)))) ∧ LENGTH rs' = LENGTH pqs →
    sol_seq rs' pqs := by
  rintro rs ts ps dep ⟨hs, hm, hd, he, hl⟩
  refine ⟨hs.1, hl, ?_⟩
  intro i hi
  have hip : i < LENGTH ps := by change i < ps.length; change ts.length = ps.length at hl; omega
  have hi1 : i+1 < LENGTH ps := by change i+1 < ps.length; change ts.length = ps.length at hl; omega
  have hw := sol_seq_is_const_or_type rs ps i ⟨hs, hip⟩
  have hw' := sol_seq_is_const_or_type rs ps (i+1) ⟨hs, hi1⟩
  have hsi := equal_ts_on_subset _ _ _ _ ⟨he i hip, FV_SND_SUBSET_FST dep ps i ⟨hd, hm, hip⟩⟩
  rw [← (equal_ts_on_FV _ _ _ hw.2).mp hsi,
    ← (equal_ts_on_FV _ _ _ hw'.1).mp (he (i+1) hi1)]
  exact hs.2.2 i (by have := hs.2.1; have := hi1; change i+1 < ps.length at this; omega)

/- HOL4: !rs rs' pqs dep. mg_sol_seq rs pqs
  /\ monotone dep
  /\ EVERY (UNCURRY dep) pqs
  /\ (!i. i < LENGTH pqs ==> equal_ts_on (EL i rs) (EL i rs') (FV (FST (EL i pqs))))
  /\ LENGTH rs' = LENGTH pqs
  ==> mg_sol_seq rs' pqs -/
theorem mg_sols_equal_ts_on :
    ∀ rs rs' pqs dep, mg_sol_seq rs pqs ∧ monotone dep ∧ EVERY (UNCURRY dep) pqs ∧ (∀ i, i < LENGTH pqs →
        equal_ts_on (EL i rs) (EL i rs') (FV (Prod.fst (EL i pqs)))) ∧ LENGTH rs' = LENGTH pqs →
    mg_sol_seq rs' pqs := by
  rintro rs ts ps dep ⟨hs, hm, hd, he, hl⟩
  refine ⟨sol_seq_equal_ts_on rs ts ps dep ⟨hs.1, hm, hd, he, hl⟩, ?_⟩
  intro us hu
  obtain ⟨es, hes, hs'⟩ := hs.2 us hu
  have hlen : rs.length = ts.length := hs.1.2.1.trans hl.symm
  refine ⟨es, hes.trans hlen, ?_⟩
  intro i hi x hx
  have hip : i < LENGTH ps := by change i < ps.length; change ts.length = ps.length at hl; omega
  have hh := he i hip x hx
  have hh' := hs' i (by omega) x hx
  change TYPE_SUBST ((EL i ts).map (Prod.map (TYPE_SUBST (EL i es)) id) ++ EL i es) (Tyvar x) = _
  rw [← TYPE_SUBST_compose, ← hh]
  simpa only [← TYPE_SUBST_compose] using hh'

/- HOL4: type1_size' l = LENGTH l + SUM (MAP type_size' l) -/
theorem type1_size'_eqn (l : List type) :
    type1_size' l = LENGTH l + SUM (MAP type_size' l) := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp [type1_size', SUM, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/- HOL4: ∀σ t.
  type_size' (TYPE_SUBST σ t) = type_size' t ⇒
  ∀x. MEM x (tyvars t) ⇒
      (∃z. TYPE_SUBST σ (Tyvar x) = Tyvar z) ∨
      (∃tc. TYPE_SUBST σ (Tyvar x) = Tyapp tc []) -/
theorem TYPE_SUBST_type_size_intr :
    ∀ σ t, type_size' (TYPE_SUBST σ t) = type_size' t → ∀ x, MEM x (tyvars t) →
      (∃ z, TYPE_SUBST σ (Tyvar x) = Tyvar z) ∨ ∃ tc, TYPE_SUBST σ (Tyvar x) = Tyapp tc [] := by
  intro s t ht x hx
  have hs : type_size' (TYPE_SUBST s (Tyvar x)) ≤ 1 := by
    apply Nat.le_of_not_gt
    intro hn
    have hh := (type_size_TYPE_SUBST_LESS'' t s).mpr ⟨x, hx, by change 1 < _; omega⟩
    omega
  cases he : TYPE_SUBST s (Tyvar x) with
  | Tyvar z => exact Or.inl ⟨z, rfl⟩
  | Tyapp c ts =>
    cases ts with
    | nil => exact Or.inr ⟨c, rfl⟩
    | cons a ts => simp only [he, type_size', type1_size'] at hs; omega

/- HOL4: ∀σ t.
  (∀x. MEM x (tyvars t) ⇒
      (∃z. TYPE_SUBST σ (Tyvar x) = Tyvar z) ∨
      (∃tc. TYPE_SUBST σ (Tyvar x) = Tyapp tc [])) ⇒
  type_size' (TYPE_SUBST σ t) = type_size' t -/
theorem TYPE_SUBST_type_size_intr' :
    ∀ σ t, (∀ x, MEM x (tyvars t) → (∃ z, TYPE_SUBST σ (Tyvar x) = Tyvar z) ∨
        ∃ tc, TYPE_SUBST σ (Tyvar x) = Tyapp tc []) → type_size' (TYPE_SUBST σ t) = type_size' t := by
  intro s t h
  have hle := type_size_TYPE_SUBST t s
  apply Nat.le_antisymm ?_ hle
  apply Nat.le_of_not_gt
  intro hlt
  obtain ⟨x, hx, hh⟩ := (type_size_TYPE_SUBST_LESS'' t s).mp hlt
  rcases h x hx with ⟨z, he⟩ | ⟨c, he⟩ <;> simp [he, type_size', type1_size'] at hh

/- HOL4: type_size' (TYPE_SUBST σ t) = type_size' t ⇒
  CARD(set(tyvars(TYPE_SUBST σ t))) ≤ CARD(set(tyvars t)) -/
theorem type_size_invariant_CARD_LESS_EQ (σ : Subst) (t : type) :
    type_size' (TYPE_SUBST σ t) = type_size' t →
      CARD (LIST_TO_SET (tyvars (TYPE_SUBST σ t))) ≤ CARD (LIST_TO_SET (tyvars t)) := by
  intro h
  apply renaming_CARD_LESS_OR_EQ' σ t
  rintro a m l ⟨ha, _, he⟩
  have he' : Tyapp m l = TYPE_SUBST σ (Tyvar a) := by simpa only [TYPE_SUBST] using he
  rcases TYPE_SUBST_type_size_intr σ t h a ha with ⟨z, hz⟩ | ⟨c, hc⟩
  · rw [hz] at he'; contradiction
  · rw [hc] at he'
    exact (type.Tyapp.inj he').2

/- HOL4: type_size' (TYPE_SUBST σ t) = type_size' t ⇒
  (CARD(set(tyvars(TYPE_SUBST σ t))) < CARD(set(tyvars t))
   ⇔
   (∃x m. MEM x (tyvars t) ∧ TYPE_SUBST σ (Tyvar x) = Tyapp m []) ∨
   (∃x y z. MEM x (tyvars t) ∧ MEM y (tyvars t) ∧ x ≠ y ∧
            TYPE_SUBST σ (Tyvar x) = TYPE_SUBST σ (Tyvar y))) -/
theorem type_size_invariant_CARD_less_IFF {α : Type} [Nonempty α] (σ : Subst) (t : type) :
    type_size' (TYPE_SUBST σ t) = type_size' t →
      (CARD (LIST_TO_SET (tyvars (TYPE_SUBST σ t))) < CARD (LIST_TO_SET (tyvars t)) ↔
        (∃ x m, MEM x (tyvars t) ∧ TYPE_SUBST σ (Tyvar x) = Tyapp m []) ∨ ∃ x y, ∃ z : α, MEM x (tyvars t) ∧
      MEM y (tyvars t) ∧ x ≠ y ∧ TYPE_SUBST σ (Tyvar x) = TYPE_SUBST σ (Tyvar y)) := by
  intro ht
  constructor
  · intro hlt
    apply Classical.byContradiction
    intro hn
    have hv : ∀ x, MEM x (tyvars t) → ∃ z, TYPE_SUBST σ (Tyvar x) = Tyvar z := by
      intro x hx
      rcases TYPE_SUBST_type_size_intr σ t ht x hx with hvar | ⟨c, hc⟩
      · exact hvar
      · exact False.elim (hn (Or.inl ⟨x, c, hx, hc⟩))
    have hi : ∀ x y, MEM x (tyvars t) ∧ MEM y (tyvars t) ∧
        TYPE_SUBST σ (Tyvar x) = TYPE_SUBST σ (Tyvar y) → x = y := by
      rintro x y ⟨hx, hy, he⟩
      apply Classical.byContradiction
      intro hne
      exact hn (Or.inr ⟨x, y, Classical.choice inferInstance, hx, hy, hne, he⟩)
    obtain ⟨r, hr⟩ := (invertible_on_tyvars t σ).mp ((invertible_on_eq' σ (tyvars t)).mpr ⟨hv, hi⟩)
    have hs : type_size' (TYPE_SUBST r (TYPE_SUBST σ t)) = type_size' (TYPE_SUBST σ t) := by
      rw [hr, ht]
    have hle := type_size_invariant_CARD_LESS_EQ r (TYPE_SUBST σ t) hs
    rw [hr] at hle
    omega
  · intro h
    have hlen : ∀ x, MEM x (tyvars t) → (tyvars (TYPE_SUBST σ (Tyvar x))).length ≤ 1 := by
      intro x hx
      rcases TYPE_SUBST_type_size_intr σ t ht x hx with ⟨z, hz⟩ | ⟨c, hc⟩
      · simp [hz, tyvars]
      · simp [hc, tyvars, holSyntaxLib.LIST_UNION]
    rcases h with ⟨x, c, hx, hc⟩ | ⟨x, y, _, hx, hy, hne, he⟩
    · exact _root_.Aux.M15PartA.card_tyvars_loss σ t hlen x hx
        (Or.inl (by simp [hc, tyvars, holSyntaxLib.LIST_UNION]))
    · exact _root_.Aux.M15PartA.card_tyvars_loss σ t hlen x hx (Or.inr ⟨y, hy, Ne.symm hne, he⟩)

/- HOL4: !rs pqs p q s dep. mg_sol_seq rs pqs
  /\ 0 < LENGTH rs
  /\ EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ p = LR_TYPE_SUBST s (LR_TYPE_SUBST (LAST rs) (SND (LAST pqs)))
  /\ ~is_instance_LR p (LR_TYPE_SUBST (LAST rs) (SND (LAST pqs)))
  /\ wf_pqs [(p,q)]
  /\ dep p q
  ==>
  ?r. mg_sol_seq ((MAP (λs. MAP (TYPE_SUBST r ## I) s ++ r) rs)++[[]]) (pqs++[(p,q)])
  /\ sol_seq_measure (LR_TYPE_SUBST (EL 0 rs) (FST $ EL 0 pqs))
        (LR_TYPE_SUBST ((λs. MAP (TYPE_SUBST r ## I) s ++ r) (EL 0 rs)) (FST $ EL 0 pqs)) -/
theorem mg_sol_ext_geq_NOT_leq :
    ∀ rs pqs p q s dep, mg_sol_seq rs pqs ∧ 0 < LENGTH rs ∧ EVERY (UNCURRY dep) pqs ∧ monotone dep ∧
      p = LR_TYPE_SUBST s (LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs))) ∧
      ¬ (is_instance_LR p (LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs)))) ∧ wf_pqs [(p, q)] ∧ dep p q →
      ∃ r, mg_sol_seq (MAP (fun s => MAP (PAIR_MAP (TYPE_SUBST r) I) s ++ r) rs ++ [[]]) (pqs ++ [(p, q)]) ∧
      sol_seq_measure (LR_TYPE_SUBST (EL 0 rs) (Prod.fst (EL 0 pqs)))
        (LR_TYPE_SUBST ((fun s => MAP (PAIR_MAP (TYPE_SUBST r) I) s ++ r) (EL 0 rs)) (Prod.fst (EL 0 pqs))) := by
  rintro rs ps p q s dep ⟨hr, hn, hd, hm, he, hnrev, hw, _⟩
  obtain ⟨r, hmg, hagree⟩ := mg_sol_ext_geq rs ps p q s dep ⟨hr, hn, hd, hm, he, hw⟩
  refine ⟨r, hmg, ?_⟩
  have hl : rs.length = ps.length := hr.1.2.1
  have hn' : 0 < rs.length := hn
  have hrs : rs ≠ [] := by intro h; simp only [h, LENGTH, List.length_nil] at hn; omega
  have hps : ps ≠ [] := by
    intro h
    have hz : ps.length = 0 := by rw [h]; rfl
    omega
  have hpr := _root_.Aux.M15PartA.last_el rs hrs
  have hpp := _root_.Aux.M15PartA.last_el ps hps
  let a := LR_TYPE_SUBST (EL 0 rs) (EL 0 ps).1
  let b := LR_TYPE_SUBST (LAST rs) (LAST ps).2
  have hwa0 := (sol_seq_is_const_or_type rs ps 0 ⟨hr.1, by change 0 < ps.length; omega⟩).1
  have hwb0 := ((_root_.Aux.M15PartA.every_mem _ _).mp hr.1.1 (LAST ps)
    (_root_.Aux.M15PartA.last_mem ps hps)).2
  have hwa : is_const_or_type a := LR_TYPE_SUBST_type_preserving _ _ hwa0
  have hwb : is_const_or_type b := LR_TYPE_SUBST_type_preserving _ _ hwb0
  have hsub : SUBSET (LIST_TO_SET (FV b)) (LIST_TO_SET (FV a)) := by
    have hh := sol_seq_FV_LR_TYPE_SUBST_SND_j_FST_i ps rs dep 0 (ps.length-1)
      ⟨hm, hd, hr.1, Nat.zero_le _, by change ps.length-1 < ps.length; omega⟩
    dsimp only [a, b]
    rw [hpr, hpp]
    simpa only [hl] using hh
  have hrb : LR_TYPE_SUBST r b = p := ((equal_ts_on_FV r s b hwb).mp hagree).trans he.symm
  have hnot : ¬ is_instance_LR (LR_TYPE_SUBST r a) a := by
    intro hi
    obtain ⟨_, _, u, hu⟩ := (is_instance_LR_eq _ _).mp hi
    obtain ⟨v, hv⟩ := (invertible_on_FV a r hwa).mpr ⟨u, hu⟩
    have hbinv : invertible_on r (FV b) := ⟨v, fun x hx => hv x (hsub x hx)⟩
    obtain ⟨w, hwinv⟩ := (invertible_on_FV b r hwb).mp hbinv
    rw [hrb] at hwinv
    exact hnrev ((is_instance_LR_eq _ _).mpr ⟨hwb, hw.1.1, w, hwinv⟩)
  have hmeasure := is_instance_LR_NOT_is_instance_LR a (LR_TYPE_SUBST r a)
    ⟨is_instance_LR_simps a r hwa, hnot⟩
  simpa only [a, LR_TYPE_SUBST_compose _ _ _ hwa0] using hmeasure

/- HOL4: !rs pqs r pq dep.
  sol_seq (r::rs) (pq::pqs)
  /\ EVERY (UNCURRY dep) (pq::pqs)
  /\ monotone dep
  /\ composable_dep dep
  ==> ?rs' k. mg_sol_seq rs' (pq::pqs)
    /\ path_starting_at dep k rs' (pq::pqs) -/
theorem mg_sol_exists' :
    ∀ rs pqs r pq dep, sol_seq (r :: rs) (pq :: pqs) ∧ EVERY (UNCURRY dep) (pq :: pqs) ∧ monotone dep ∧
      composable_dep dep → ∃ rs' k, mg_sol_seq rs' (pq :: pqs) ∧ path_starting_at dep k rs' (pq :: pqs) := by
  rintro rs pqs r pq dep ⟨hsol, hdep, hmon, hcomp⟩
  have aux : ∀ n (ps : List (Node × Node)) (us : List Subst), ps.length = n+1 →
      sol_seq us ps → EVERY (UNCURRY dep) ps →
      ∃ ts k, mg_sol_seq ts ps ∧ path_starting_at dep k ts ps := by
    intro n
    induction n with
    | zero =>
      intro ps us hlen hs hd
      obtain ⟨x, rfl⟩ := _root_.Aux.M15PartA.singleton_of_length_one ps hlen
      have hp : path_starting_at dep 0 [[]] [x] :=
        ⟨hs.1, by simp, rfl, by simpa using hd, equiv_ts_on_refl _ _,
          hs.1, rfl, by intro i hi; simp at hi⟩
      exact ⟨[[]], 0, path_starting_at_0_mg_sol _ _ dep ⟨hmon, hp⟩, hp⟩
    | succ n ih =>
      intro ps us hlen hs hd
      have hlen' : ps.length = n+1+1 := hlen
      have hus : us.length = n+1+1 := hs.2.1.trans hlen'
      have htlen : (TAKE (n+1) ps).length = n+1 := by simp [TAKE, hlen']
      have hdt : EVERY (UNCURRY dep) (TAKE (n+1) ps) :=
        (_root_.Aux.M15PartA.every_mem _ _).mpr
          (fun x hx => (_root_.Aux.M15PartA.every_mem _ _).mp hd x (List.mem_of_mem_take hx))
      obtain ⟨ts, k, ht, hp⟩ := ih (TAKE (n+1) ps) (TAKE (n+1) us) htlen
        (sol_seq_TAKE us ps (n+1) ⟨hs, by change n+1 ≤ us.length; omega⟩) hdt
      have hts : ts.length = n+1 := ht.1.2.1.trans htlen
      have hk : k < ts.length := hp.2.1
      have hx := (sol_seq_is_const_or_type us ps (n+1) ⟨hs, by change n+1 < ps.length; omega⟩)
      have hlastR : LAST ts = EL n ts := by
        have hh := _root_.Aux.M15PartA.last_el ts (by intro he; simp [he] at hts)
        simpa only [hts, Nat.add_sub_cancel] using hh
      have hlastP : LAST (TAKE (n+1) ps) = EL n ps := by
        have hh := _root_.Aux.M15PartA.last_el (TAKE (n+1) ps) (by intro he; simp [he] at htlen)
        simpa only [htlen, Nat.add_sub_cancel,
          _root_.Aux.M15PartA.el_take ps n (n+1) (by omega)] using hh
      have happ := _root_.Aux.M15PartA.take_append_el (n+1) ps hlen'
      have hcases := sol_ex_non_orth ps us ts dep (n+1) k
        ⟨hs, hus, hd, hcomp, hmon, ht, hp⟩
      simp only [PRE, Nat.add_sub_cancel, ← hlastR, ← hlastP] at hcases
      rcases hcases with hge | hle
      · obtain ⟨_, _, s, he⟩ := (is_instance_LR_eq _ _).mp hge
        obtain ⟨v, hv, _⟩ := mg_sol_ext_geq ts (TAKE (n+1) ps) (EL (n+1) ps).1 (EL (n+1) ps).2 s dep
          ⟨ht, by change 0 < ts.length; omega, hdt, hmon, he.symm, ⟨hx, trivial⟩⟩
        let vs := MAP (fun s => MAP (PAIR_MAP (TYPE_SUBST v) I) s ++ v) ts ++ [[]]
        have hvs : vs.length = n+1+1 := by simp only [vs, MAP, List.length_append, List.length_map,
            List.length_cons, List.length_nil, hts]
        have hmg : mg_sol_seq vs ps := by simpa only [← happ] using hv
        refine ⟨vs, n+1, hmg, hmg.1.1, by omega, hmg.1.2.1, ?_, ?_, ?_⟩
        · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
          intro x hx'
          exact (_root_.Aux.M15PartA.every_mem _ _).mp hd x (List.mem_of_mem_drop hx')
        · have he0 : EL (n+1) vs = [] := by
            have hh := _root_.Aux.M15PartA.el_append_right
              (MAP (fun s => MAP (PAIR_MAP (TYPE_SUBST v) I) s ++ v) ts) [[]] 0
            simpa [MAP, hts, vs, EL, HD] using hh
          rw [he0]
          exact equiv_ts_on_refl _ _
        · exact sol_seq_DROP vs ps (n+1) ⟨hmg.1, by change n+1 ≤ vs.length; omega⟩
      · obtain ⟨_, _, s, he⟩ := (is_instance_LR_eq _ _).mp hle
        have hv := mg_sol_ext_leq ts (TAKE (n+1) ps) (EL (n+1) ps).1 (EL (n+1) ps).2 s dep
          ⟨ht, by change 0 < ts.length; omega, hdt, hmon, he, ⟨hx, trivial⟩⟩
        have hmg : mg_sol_seq (ts ++ [s]) ps := by simpa only [← happ] using hv
        have hks : k < (ts ++ [s]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        refine ⟨ts ++ [s], k, hmg, hmg.1.1, hks, hmg.1.2.1, ?_, ?_, ?_⟩
        · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
          intro x hx'
          exact (_root_.Aux.M15PartA.every_mem _ _).mp hd x (List.mem_of_mem_drop hx')
        · rw [_root_.Aux.M15PartA.el_append_left ts [s] k hk]
          simpa only [_root_.Aux.M15PartA.el_take ps k (n+1) (by omega)] using hp.2.2.2.2.1
        · apply sol_seq_DROP _ _ k
          refine ⟨hmg.1, ?_⟩
          change k ≤ (ts ++ [s]).length
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
  exact aux pqs.length (pq :: pqs) (r :: rs) rfl hsol hdep

/- HOL4: !rs pqs dep.
  0 < LENGTH rs
  /\ sol_seq rs pqs
  /\ EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ composable_dep dep
  ==> ?rs' k. mg_sol_seq rs' pqs
    /\ path_starting_at dep k rs' pqs -/
theorem mg_sol_exists :
    ∀ rs pqs dep, 0 < LENGTH rs ∧ sol_seq rs pqs ∧ EVERY (UNCURRY dep) pqs ∧ monotone dep ∧
      composable_dep dep → ∃ rs' k, mg_sol_seq rs' pqs ∧ path_starting_at dep k rs' pqs := by
  rintro rs ps dep ⟨hl, hs, hd, hm, hc⟩
  cases rs with
  | nil => simp at hl
  | cons r rs =>
    cases ps with
    | nil => have := hs.2.1; simp at this
    | cons p ps => exact mg_sol_exists' rs ps r p dep ⟨hs, hd, hm, hc⟩

/- HOL4: !rs pqs dep.
  0 < LENGTH pqs
  /\ sol_seq rs pqs
  /\ set pqs SUBSET (UNCURRY dep)
  /\ monotone dep
  /\ composable_dep dep
  ==> ?rs' k. mg_sol_seq rs' pqs
    /\ invertible_on (EL k rs') (FV (FST (EL k pqs)))
    /\ k < LENGTH pqs -/
theorem mg_sol_exists_essence :
    ∀ rs pqs dep, 0 < LENGTH pqs ∧ sol_seq rs pqs ∧ SUBSET (LIST_TO_SET pqs) (UNCURRY dep) ∧ monotone dep ∧
      composable_dep dep → ∃ rs' k, mg_sol_seq rs' pqs ∧ invertible_on (EL k rs') (FV (Prod.fst (EL k pqs))) ∧
      k < LENGTH pqs := by
  rintro rs ps dep ⟨hl, hs, hd, hm, hc⟩
  obtain ⟨ts, k, ht, hk⟩ := mg_sol_exists rs ps dep
    ⟨by change 0 < rs.length; rw [hs.2.1]; exact hl, hs, (_root_.Aux.M15PartA.every_mem _ _).mpr hd, hm, hc⟩
  refine ⟨ts, k, ht, ?_, ?_⟩
  · exact (invertible_on_equiv_ts_on_FV _ _ (mg_sol_seq_is_const_or_type ts ps k
      ⟨ht, by change k < ps.length; rw [← hk.2.2.1]; exact hk.2.1⟩).1).mpr
      ((equiv_ts_on_symm _ _ _).mp hk.2.2.2.2.1)
  · change k < ps.length
    rw [← hk.2.2.1]
    exact hk.2.1

end holSyntaxCyclicity
namespace Aux.M15PartA
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar holSyntaxCyclicity

theorem mg_last_equiv (rs ts : List Subst) (ps : List (Node × Node)) (dep : Node → Node → Prop)
    (hr : mg_sol_seq rs ps) (ht : mg_sol_seq ts ps) (hm : monotone dep)
    (hd : EVERY (UNCURRY dep) ps) (hne : 0 < rs.length) :
    equiv (LR_TYPE_SUBST (LAST rs) (LAST ps).2) (LR_TYPE_SUBST (LAST ts) (LAST ps).2) := by
  have hl := hr.1.2.1
  have hlt := ht.1.2.1
  change rs.length = ps.length at hl
  change ts.length = ps.length at hlt
  have hi : rs.length-1 < ps.length := by omega
  have hw := (mg_sol_seq_is_const_or_type rs ps (rs.length-1) ⟨hr, hi⟩).2
  have he := equiv_ts_on_subset _ _ _ _
    ⟨mg_solution rs ts ps ⟨hr, ht⟩ (rs.length-1) (by change rs.length-1 < rs.length; omega),
      FV_SND_SUBSET_FST dep ps (rs.length-1) ⟨hd, hm, hi⟩⟩
  obtain ⟨e, he, hh⟩ := (equiv_ts_on_FV _ _ _ hw).mp he
  refine ⟨e, he, ?_⟩
  have hrs : rs ≠ [] := by intro hh; simp [hh] at hne
  have hts : ts ≠ [] := by
    intro hempty
    have hz : ts.length = 0 := by rw [hempty]; rfl
    omega
  have hps : ps ≠ [] := by
    intro hempty
    have hz : ps.length = 0 := by rw [hempty]; rfl
    omega
  have hers : EL (rs.length-1) rs = LAST rs := (last_el rs hrs).symm
  have hets : EL (rs.length-1) ts = LAST ts := by
    rw [show rs.length = ts.length by omega]
    exact (last_el ts hts).symm
  have heps : EL (rs.length-1) ps = LAST ps := by
    rw [hl]
    exact (last_el ps hps).symm
  simpa only [hers, hets, heps] using hh

end Aux.M15PartA
namespace holSyntaxCyclicity
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar

/- HOL4: !pqs p rs dep. has_mg_sol_leq pqs p /\ mg_sol_seq rs pqs
  /\ monotone dep
  /\ EVERY (UNCURRY dep) pqs
  ==> is_instance_LR p (LR_TYPE_SUBST (LAST rs) (SND (LAST pqs))) -/
theorem has_mg_sol_leq_imp :
    ∀ pqs p rs dep, has_mg_sol_leq pqs p ∧ mg_sol_seq rs pqs ∧ monotone dep ∧ EVERY (UNCURRY dep) pqs →
      is_instance_LR p (LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs))) := by
  rintro ps p rs dep ⟨⟨ts, ht, hp, hlen, hi⟩, hr, hm, hd⟩
  have heq := _root_.Aux.M15PartA.mg_last_equiv ts rs ps dep ht hr hm hd hlen
  have hps : ps ≠ [] := by
    intro hempty
    have hl : ts.length = ps.length := ht.1.2.1
    have hz : ps.length = 0 := by rw [hempty]; rfl
    omega
  have hwlast := (_root_.Aux.M15PartA.every_mem _ _).mp hr.1.1 _ (_root_.Aux.M15PartA.last_mem ps hps)
  have hwnew := LR_TYPE_SUBST_type_preserving (LAST ps).2 (LAST rs) hwlast.2
  obtain ⟨e, he, hh⟩ := heq
  rw [hh] at hi
  exact (is_instance_LR_var_renaming2 p _ e ⟨he, hp, hwnew⟩).mp hi

/- HOL4: !pqs p rs dep. has_mg_sol_geq pqs p /\ mg_sol_seq rs pqs
  /\ monotone dep
  /\ EVERY (UNCURRY dep) pqs
  ==> is_instance_LR (LR_TYPE_SUBST (LAST rs) (SND (LAST pqs))) p -/
theorem has_mg_sol_geq_imp :
    ∀ pqs p rs dep, has_mg_sol_geq pqs p ∧ mg_sol_seq rs pqs ∧ monotone dep ∧ EVERY (UNCURRY dep) pqs →
      is_instance_LR (LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs))) p := by
  rintro ps p rs dep ⟨⟨ts, ht, hp, hlen, hi⟩, hr, hm, hd⟩
  have heq := _root_.Aux.M15PartA.mg_last_equiv ts rs ps dep ht hr hm hd hlen
  have hps : ps ≠ [] := by
    intro hempty
    have hl : ts.length = ps.length := ht.1.2.1
    have hz : ps.length = 0 := by rw [hempty]; rfl
    omega
  have hwlast := (_root_.Aux.M15PartA.every_mem _ _).mp hr.1.1 _ (_root_.Aux.M15PartA.last_mem ps hps)
  have hwnew := LR_TYPE_SUBST_type_preserving (LAST ps).2 (LAST rs) hwlast.2
  obtain ⟨e, he, hh⟩ := heq
  rw [hh] at hi
  exact (is_instance_LR_var_renaming1 _ p e ⟨he, hwnew, hp⟩).mp hi

/- HOL4: !s. 1 < LENGTH s ==> HD s::TL (FRONT s) = FRONT s -/
theorem CONS_FRONT {α : Type} [Nonempty α] :
    ∀ (s : List α), 1 < LENGTH s → HD s :: TL (FRONT s) = FRONT s := by
  intro s h
  cases s with
  | nil => simp at h
  | cons a xs => cases xs <;> simp_all [HD, TL, FRONT]

/- HOL4: !l P. ~NULL l /\ EVERY P l ==> EVERY P (FRONT l) -/
theorem EVERY_FRONT {α : Type} [Nonempty α] :
    ∀ (l : List α) P, ¬ NULL l ∧ EVERY P l → EVERY P (FRONT l) := by
  intro l P
  induction l with
  | nil => simp [NULL]
  | cons a xs ih =>
    cases xs with
    | nil => simp [EVERY, FRONT]
    | cons b xs =>
      intro h
      exact ⟨h.2.1, ih ⟨by simp [NULL], h.2.2⟩⟩

/- HOL4: !rs pqs dep.
  1 < LENGTH rs
  /\ EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ composable_dep dep
  /\ sol_seq rs pqs
  ==> has_mg_sol_leq (FRONT pqs) (FST (LAST pqs))
  \/ has_mg_sol_geq (FRONT pqs) (FST (LAST pqs)) -/
theorem leq_geq_monotone_composable :
    ∀ rs pqs dep, 1 < LENGTH rs ∧ EVERY (UNCURRY dep) pqs ∧ monotone dep ∧ composable_dep dep ∧
      sol_seq rs pqs → has_mg_sol_leq (FRONT pqs) (Prod.fst (LAST pqs)) ∨
      has_mg_sol_geq (FRONT pqs) (Prod.fst (LAST pqs)) := by
  rintro rs ps dep ⟨hlen, hd, hm, hc, hs⟩
  have hl : rs.length = ps.length := hs.2.1
  change 1 < rs.length at hlen
  let n := ps.length-1
  have hn : 0 < n := by dsimp [n]; omega
  have hnp : n < ps.length := by dsimp [n]; omega
  have hnr : n ≤ rs.length := by omega
  have hps : ps ≠ [] := by
    intro hempty
    have hz : ps.length = 0 := by rw [hempty]; rfl
    omega
  have htake : (TAKE n ps).length = n := by simp [TAKE, Nat.min_eq_left (Nat.le_of_lt hnp)]
  have hseq := sol_seq_TAKE rs ps n ⟨hs, hnr⟩
  have hdp : EVERY (UNCURRY dep) (TAKE n ps) := (_root_.Aux.M15PartA.every_mem _ _).mpr
    (fun x hx => (_root_.Aux.M15PartA.every_mem _ _).mp hd x (List.mem_of_mem_take hx))
  obtain ⟨ts, k, ht, hp⟩ := mg_sol_exists (TAKE n rs) (TAKE n ps) dep
    ⟨by simpa [TAKE, Nat.min_eq_left hnr] using hn, hseq, hdp, hm, hc⟩
  have hts : ts.length = n := ht.1.2.1.trans htake
  have htsne : ts ≠ [] := by
    intro hempty
    have hz : ts.length = 0 := by rw [hempty]; rfl
    omega
  have htakene : TAKE n ps ≠ [] := by
    intro hempty
    have hz : (TAKE n ps).length = 0 := by rw [hempty]; rfl
    omega
  have he : LR_TYPE_SUBST (LAST ts) (LAST (TAKE n ps)).2 =
      LR_TYPE_SUBST (EL (PRE n) ts) (EL (PRE n) ps).2 := by
    rw [_root_.Aux.M15PartA.last_el ts htsne, _root_.Aux.M15PartA.last_el (TAKE n ps) htakene]
    simp only [hts, htake, PRE, _root_.Aux.M15PartA.el_take ps (n-1) n (by omega)]
  have hlast : LAST ps = EL n ps := _root_.Aux.M15PartA.last_el ps hps
  have hfront : FRONT ps = TAKE n ps := FRONT_TAKE_PRE ps (by cases ps <;> simp_all [NULL])
  have hw := (_root_.Aux.M15PartA.every_mem _ _).mp hs.1 _ (_root_.Aux.M15PartA.last_mem ps hps)
  have ho := sol_ex_non_orth ps rs ts dep n k
    ⟨hs, by change rs.length = n+1; dsimp [n]; omega, hd, hc, hm, ht, hp⟩
  rw [hfront]
  rcases ho with ho | ho
  · exact Or.inr ⟨ts, ht, hw.1, by omega, by simpa only [he, hlast] using ho⟩
  · exact Or.inl ⟨ts, ht, hw.1, by omega, by simpa only [he, hlast] using ho⟩

end holSyntaxCyclicity
namespace Aux.M15PartA
open HOL overloading_holSyntax overloading_holSyntaxExtra holSyntaxCyclicity

theorem path_append (dep : Node → Node → Prop) (rs : List Subst) (ps : List (Node × Node))
    (r : Subst) (pq : Node × Node) (hp : path_starting_at dep 0 rs ps)
    (hw : is_const_or_type pq.1 ∧ is_const_or_type pq.2) (hd : dep pq.1 pq.2)
    (hb : LR_TYPE_SUBST (LAST rs) (LAST ps).2 = LR_TYPE_SUBST r pq.1) :
    path_starting_at dep 0 (rs ++ [r]) (ps ++ [pq]) := by
  have hn : 0 < rs.length := hp.2.1
  have hpn : 0 < ps.length := by have hl := hp.2.2.1; omega
  refine ⟨(wf_pqs_APPEND _ _).mpr ⟨hp.1, ⟨hw, trivial⟩⟩,
    by simp, by simp [hp.2.2.1], ?_, ?_, ?_⟩
  · apply (every_mem _ _).mpr
    intro x hx
    rcases List.mem_append.mp (show x ∈ ps ++ [pq] from hx) with hx | hx
    · exact (every_mem _ _).mp hp.2.2.2.1 x (by simpa using hx)
    · have he : x = pq := by simpa using hx
      subst x
      exact hd
  · simpa only [el_append_left rs [r] 0 hn, el_append_left ps [pq] 0 hpn]
      using hp.2.2.2.2.1
  · have hs : sol_seq [r] [pq] := ⟨⟨hw, trivial⟩, rfl, by intro i hi; simp at hi⟩
    simpa only [List.drop_zero] using sol_seq_APPEND_imp rs [r] ps [pq]
      ⟨by simpa only [List.drop_zero] using hp.2.2.2.2.2, hs, hb⟩

end Aux.M15PartA
namespace holSyntaxCyclicity
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar

/- HOL4: !pqs dep n.
  EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ seq_asc pqs
  /\ 0 < n /\ n < LENGTH pqs
  ==> ?rs. mg_sol_seq rs (TAKE n pqs)
  /\ path_starting_at dep 0 rs (TAKE n pqs) -/
theorem seq_asc_mg_sol_path :
    ∀ pqs dep n, EVERY (UNCURRY dep) pqs ∧ monotone dep ∧ seq_asc pqs ∧ 0 < n ∧ n < LENGTH pqs →
      ∃ rs, mg_sol_seq rs (TAKE n pqs) ∧ path_starting_at dep 0 rs (TAKE n pqs) := by
  intro ps dep n
  induction n with
  | zero => rintro ⟨_,_,_,hn,_⟩; omega
  | succ n ih =>
    rintro ⟨hd,hm,ha,hn,hlt⟩
    change n+1 < ps.length at hlt
    have hwpre : wf_pqs (TAKE (n+1) ps) := (_root_.Aux.M15PartA.every_mem _ _).mpr
      (fun x hx => (_root_.Aux.M15PartA.every_mem _ _).mp ha.1 x (List.mem_of_mem_take hx))
    have hdep : EVERY (UNCURRY dep) (TAKE (n+1) ps) := (_root_.Aux.M15PartA.every_mem _ _).mpr
      (fun x hx => (_root_.Aux.M15PartA.every_mem _ _).mp hd x (List.mem_of_mem_take hx))
    have hlen : (TAKE (n+1) ps).length = n+1 := by simp [TAKE,Nat.min_eq_left (Nat.le_of_lt hlt)]
    cases n with
    | zero =>
      obtain ⟨pq,hpq⟩ := _root_.Aux.M15PartA.singleton_of_length_one (TAKE 1 ps) hlen
      rw [hpq] at hwpre hdep ⊢
      have hpath : path_starting_at dep 0 [[]] [pq] :=
        ⟨hwpre,by decide,rfl,hdep,equiv_ts_on_refl _ _,⟨hwpre,rfl,by intro i hi; simp at hi⟩⟩
      exact ⟨[[]],path_starting_at_0_mg_sol _ _ dep ⟨hm,hpath⟩,hpath⟩
    | succ n =>
      obtain ⟨rs,hr,hp⟩ := ih ⟨hd,hm,ha,by omega,by change n+1 < ps.length; omega⟩
      have hdeppre : EVERY (UNCURRY dep) (TAKE (n+1) ps) :=
        (_root_.Aux.M15PartA.every_mem _ _).mpr
          (fun x hx => (_root_.Aux.M15PartA.every_mem _ _).mp hd x (List.mem_of_mem_take hx))
      have hinst := has_mg_sol_leq_imp (TAKE (n+1) ps) (EL (n+1) ps).1 rs dep
        ⟨ha.2 (n+1) ⟨by omega,by omega⟩,hr,hm,hdeppre⟩
      obtain ⟨_,_,s,hs⟩ := (is_instance_LR_eq _ _).mp hinst
      have hpq := (_root_.Aux.M15PartA.every_mem _ _).mp ha.1 (EL (n+1) ps)
        (_root_.Aux.M15PartA.el_mem ps (n+1) (by omega))
      have hdpq := (_root_.Aux.M15PartA.every_mem _ _).mp hd (EL (n+1) ps)
        (_root_.Aux.M15PartA.el_mem ps (n+1) (by omega))
      have hlenr : 0 < rs.length := hp.2.1
      have he : TAKE (n+2) ps = TAKE (n+1) ps ++ [EL (n+1) ps] := by
        have hh := _root_.Aux.M15PartA.take_append_el (n+1) (TAKE (n+2) ps) hlen
        simpa only [TAKE,List.take_take,Nat.min_eq_left (show n+1 ≤ n+2 by omega),
          _root_.Aux.M15PartA.el_take ps (n+1) (n+2) (by omega)] using hh
      rw [he]
      exact ⟨rs ++ [s], mg_sol_ext_leq rs (TAKE (n+1) ps) _ _ s dep
        ⟨hr,hlenr,hdeppre,hm,hs,⟨hpq,trivial⟩⟩,
        _root_.Aux.M15PartA.path_append dep rs (TAKE (n+1) ps) s (EL (n+1) ps) hp hpq hdpq hs.symm⟩

/- HOL4: !i P s. every P s /\ ~LFINITE s
  ==>  EVERY P (THE (LTAKE i s)) -/
theorem every_LTAKE_EVERY' {α : Type} [Nonempty α] :
    ∀ i P (s : llist α), HOL.llist.every P s ∧ ¬ LFINITE s → EVERY P (THE (LTAKE i s)) := by
  rintro i P s ⟨hp, hn⟩
  obtain ⟨xs, ht, _⟩ := _root_.Aux.M15PartA.take_infinite i s hn
  simpa only [ht, THE] using _root_.Aux.M15PartA.take_every i s xs P ht hp

/- HOL4: !ll k. ~LFINITE ll ==> ~LFINITE (THE (LDROP k ll)) -/
theorem NOT_LFINITE_LDROP {α : Type} [Nonempty α] :
    ∀ (ll : llist α) k, ¬ LFINITE ll → ¬ LFINITE (THE (LDROP k ll)) := by
  intro ll k hn
  obtain ⟨t, hd, ht, _⟩ := _root_.Aux.M15PartA.drop_infinite k ll hn
  simpa only [hd, THE] using ht

/- HOL4: !s i j k. ~LFINITE s /\ i < j
  ==>
  EL i (THE (LTAKE j (THE (LDROP k s)))) = THE (LNTH (k+i) s) -/
theorem EL_LTAKE_LDROP_LNTH {α : Type} [Nonempty α] :
    ∀ (s : llist α) i j k, ¬ LFINITE s ∧ i < j → EL i (THE (LTAKE j (THE (LDROP k s)))) = THE (LNTH (k + i) s) := by
  rintro s i j k ⟨hs, hij⟩
  obtain ⟨t, hd, ht, hn⟩ := _root_.Aux.M15PartA.drop_infinite k s hs
  obtain ⟨xs, hx, _⟩ := _root_.Aux.M15PartA.take_infinite j t ht
  rw [hd, THE, hx, THE]
  have he := _root_.Aux.M15PartA.take_nth j t xs hx i hij
  rw [← hn i, he, THE]

/- HOL4: !i:num. THE (LDROP i (LGENLIST I NONE))
  = LUNFOLD (λn. SOME (n+1,n)) i -/
theorem LDROP_LUNFOLD_LGENLIST :
    ∀ i, THE (LDROP i (LGENLIST I none)) = LUNFOLD (fun n => some (n + 1, n)) i := by
  intro i
  have hi : ¬ LFINITE (LGENLIST I none : llist Nat) := by
    intro hf
    obtain ⟨n, hn⟩ := _root_.Aux.M6PartB.boundFinite _ hf
    have he := _root_.Aux.M6PartB.genRep (I : Nat → Nat) n
    rw [hn] at he
    contradiction
  obtain ⟨t, ht, _, hn⟩ := _root_.Aux.M15PartA.drop_infinite i (LGENLIST I none) hi
  rw [ht, THE]
  have hu : ∀ n i, LNTH n (LUNFOLD (fun n : Nat => some (n+1,n)) i) = some (i+n) := by
    intro n
    induction n with
    | zero => intro i; rw [_root_.Aux.M6PartB.unfoldStep]; exact _root_.Aux.M6PartB.nthHead _ _
    | succ n ih =>
      intro i
      rw [_root_.Aux.M6PartB.unfoldStep, _root_.Aux.M6PartB.nthCons, ih]
      congr 1
      omega
  apply _root_.Aux.M5PartC.lext
  intro n
  rw [← _root_.Aux.M6PartB.nthRep, ← _root_.Aux.M6PartB.nthRep, hn, hu,
    _root_.Aux.M6PartB.nthRep, _root_.Aux.M6PartB.genRep]
  rfl

/- HOL4: !i. LNTH i (LGENLIST I NONE) = SOME i -/
theorem LGENLIST_num :
    ∀ i, LNTH i (LGENLIST I none) = some i := by
  intro i
  exact (_root_.Aux.M6PartB.nthRep i _).trans (_root_.Aux.M6PartB.genRep I i)

/- HOL4: !k ll e. ~LFINITE ll /\ LNTH k ll = SOME e /\ P e
  ==> ?n. LNTH n (LFILTER P ll) = SOME e -/
theorem LNTH_LFILTER1 {α : Type} [Nonempty α] (P : α → Prop) :
    ∀ k (ll : llist α) e, ¬ LFINITE ll ∧ LNTH k ll = some e ∧ P e → ∃ n, LNTH n (LFILTER P ll) = some e := by
  rintro k ll e ⟨_,hk,hp⟩
  exact _root_.Aux.M15PartA.filter_contains P ll k 0 e (Nat.zero_le _) hk hp

/- HOL4: !P ll. ~LFINITE (LFILTER P ll) ==> ~LFINITE ll -/
theorem NOT_LFINITE_LFILTER {α : Type} [Nonempty α] :
    ∀ P (ll : llist α), ¬ LFINITE (LFILTER P ll) → ¬ LFINITE ll := by
  intro P ll hn hf
  obtain ⟨N,hN⟩ := _root_.Aux.M15PartA.length_rel_finite ll hf
  obtain ⟨n,_,hrel⟩ := _root_.Aux.M15PartA.filter_length P ll N hN 0
  exact hn (_root_.Aux.M15PartA.length_rel_finite' _ n hrel)

/- HOL4: !ll k. ~LFINITE ll ==> LENGTH (THE (LTAKE k ll)) = k -/
theorem NOT_LFINITE_LENGTH {α : Type} [Nonempty α] :
    ∀ (ll : llist α) k, ¬ LFINITE ll → LENGTH (THE (LTAKE k ll)) = k := by
  intro ll k hn
  obtain ⟨xs, hx, hl⟩ := _root_.Aux.M15PartA.take_infinite k ll hn
  simpa only [hx, THE] using hl

/- HOL4: !P ll. LFINITE ll ==> LFINITE (LFILTER P ll) -/
theorem LFINITE_LFILTER {α : Type} [Nonempty α] :
    ∀ P (ll : llist α), LFINITE ll → LFINITE (LFILTER P ll) := by
  intro P ll hf
  apply Classical.byContradiction
  intro hn
  exact NOT_LFINITE_LFILTER P ll hn hf

/- HOL4: !P ll. LFINITE ll ==>
  THE(LLENGTH (LFILTER P ll)) <= THE (LLENGTH ll) -/
theorem LLENGTH_LFILTER_LEQ {α : Type} [Nonempty α] :
    ∀ P (ll : llist α), LFINITE ll → THE (LLENGTH (LFILTER P ll)) ≤ THE (LLENGTH ll) := by
  intro P ll hf
  obtain ⟨N,hN⟩ := _root_.Aux.M15PartA.length_rel_finite ll hf
  obtain ⟨n,hn,hrel⟩ := _root_.Aux.M15PartA.filter_length P ll N hN 0
  rw [_root_.Aux.M15PartA.length_rel_value ll N hN,
    _root_.Aux.M15PartA.length_rel_value (LFILTER P ll) n hrel]
  simpa only [THE,Nat.sub_zero] using hn

/- HOL4: !ll n k.
  infin_or_leq ll k T /\ n < k ==> LNTH n ll = SOME (EL n (THE (LTAKE k ll))) -/
theorem LNTH_EL_LTAKE {α : Type} [Nonempty α] :
    ∀ (ll : llist α) n k, infin_or_leq ll k True ∧ n < k → LNTH n ll = some (EL n (THE (LTAKE k ll))) := by
  rintro ll n k ⟨hb, hnk⟩
  have hex : ∃ xs, LTAKE k ll = some xs ∧ xs.length = k := by
    rcases hb with hi | ⟨hf, hk, _⟩
    · exact _root_.Aux.M15PartA.take_infinite k ll hi
    · exact _root_.Aux.M15PartA.take_finite k ll hf hk
  obtain ⟨xs, hx, _⟩ := hex
  simpa only [hx, THE] using _root_.Aux.M15PartA.take_nth k ll xs hx n hnk

/- HOL4: !k l ll. infin_or_leq ll l T
  ==> LNTH k (THE (LDROP l ll)) = LNTH (k+l) ll -/
theorem LNTH_THE_DROP {α : Type} [Nonempty α] :
    ∀ k l (ll : llist α), infin_or_leq ll l True → LNTH k (THE (LDROP l ll)) = LNTH (k + l) ll := by
  intro k l ll hb
  have hex : ∃ xs, LTAKE l ll = some xs ∧ xs.length = l := by
    rcases hb with hi | ⟨hf, hl, _⟩
    · exact _root_.Aux.M15PartA.take_infinite l ll hi
    · exact _root_.Aux.M15PartA.take_finite l ll hf hl
  obtain ⟨xs, hx, _⟩ := hex
  obtain ⟨t, ht, hn⟩ := _root_.Aux.M15PartA.drop_of_take l ll xs hx
  simpa only [ht, THE, Nat.add_comm] using hn k

/- HOL4: !k ll. infin_or_leq ll (SUC k) T
  ==> THE (LTAKE (SUC k) ll) = THE (LTAKE k ll) ++ [THE (LNTH k ll)]
  /\ IS_SOME (LTAKE (SUC k) ll)
  /\ IS_SOME (LTAKE k ll)
  /\ IS_SOME (LNTH k ll) -/
theorem LTAKE_CONS {α : Type} [Nonempty α] :
    ∀ k (ll : llist α), infin_or_leq ll (Nat.succ k) True →
      THE (LTAKE (Nat.succ k) ll) = THE (LTAKE k ll) ++ [THE (LNTH k ll)] ∧ IS_SOME (LTAKE (Nat.succ k) ll) ∧
      IS_SOME (LTAKE k ll) ∧ IS_SOME (LNTH k ll) := by
  intro k ll hb
  have hex : ∃ xs, LTAKE (k+1) ll = some xs ∧ xs.length = k+1 := by
    rcases hb with hi | ⟨hf, hl, _⟩
    · exact _root_.Aux.M15PartA.take_infinite (k+1) ll hi
    · exact _root_.Aux.M15PartA.take_finite (k+1) ll hf hl
  obtain ⟨xs, hx, _⟩ := hex
  obtain ⟨ys, a, hy, ha, he⟩ := _root_.Aux.M15PartA.take_snoc k ll xs hx
  simp only [hx, hy, ha, THE, IS_SOME]
  exact ⟨he, trivial, trivial, trivial⟩

/- HOL4: !opt k. less_opt k opt =
    (opt = NONE \/ ?l. opt = SOME l /\ k < l) -/
theorem less_opt_cases :
    ∀ opt k, less_opt k opt ↔ opt = none ∨ ∃ l, opt = some l ∧ k < l := by
  intro opt k
  cases opt <;> simp [less_opt]

/- HOL4: !ll. ~LFINITE ll <=> LLENGTH ll = NONE -/
theorem NOT_LFINITE_LLENGTH_NONE {α : Type} [Nonempty α] :
    ∀ (ll : llist α), ¬ LFINITE ll ↔ LLENGTH ll = none := by
  intro ll
  by_cases h : LFINITE ll <;> simp [LLENGTH, h]

/- HOL4: !n ll. less_opt n (LLENGTH ll) ==> LENGTH (THE (LTAKE n ll)) = n -/
theorem less_opt_LENGTH_THE_LTAKE {α : Type} [Nonempty α] :
    ∀ n (ll : llist α), less_opt n (LLENGTH ll) → LENGTH (THE (LTAKE n ll)) = n := by
  have aux : ∀ n (ll : llist α), infin_or_leq ll (n+1) True → LENGTH (THE (LTAKE n ll)) = n := by
    intro n
    induction n with
    | zero => intro ll _; rfl
    | succ n ih =>
      intro ll h
      have h' : infin_or_leq ll (n+1) True := by
        rcases h with h | ⟨hf, hl, _⟩
        · exact Or.inl h
        · exact Or.inr ⟨hf, by omega, True.intro⟩
      rw [(LTAKE_CONS n ll h').1]
      have hlen := ih ll h'
      simpa using congrArg Nat.succ hlen
  intro n ll h
  apply aux n ll
  by_cases hf : LFINITE ll
  · exact Or.inr ⟨hf, by simpa [LLENGTH, hf, less_opt, THE] using h, True.intro⟩
  · exact Or.inl hf

/- HOL4: !ll k. infin_or_leq ll k T ==> IS_SOME(LTAKE k ll) -/
theorem infin_or_leq_IS_SOME_LTAKE {α : Type} [Nonempty α] :
    ∀ (ll : llist α) k, infin_or_leq ll k True → IS_SOME (LTAKE k ll) := by
  intro ll k h
  cases k with
  | zero => trivial
  | succ k => exact (LTAKE_CONS k ll h).2.1

/- HOL4: !ll k. infin_or_leq ll k T ==> LENGTH (THE (LTAKE k ll)) = k -/
theorem infin_or_leq_LENGTH_LTAKE_EQ {α : Type} [Nonempty α] :
    ∀ (ll : llist α) k, infin_or_leq ll k True → LENGTH (THE (LTAKE k ll)) = k := by
  intro ll k h
  induction k with
  | zero => rfl
  | succ k ih =>
    have h' : infin_or_leq ll k True := by
      rcases h with h | ⟨hf, hl, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨hf, by omega, True.intro⟩
    rw [(LTAKE_CONS k ll h).1]
    simpa using congrArg Nat.succ (ih h')

/- HOL4: !ll k i. ~LFINITE ll
  ==> DROP k (THE (LTAKE (i + k) ll)) = THE (LTAKE i (THE (LDROP k ll))) -/
theorem DROP_LTAKE_EQ_LTAKE_LDROP {α : Type} [Nonempty α] :
    ∀ (ll : llist α) k i, ¬ LFINITE ll → DROP k (THE (LTAKE (i + k) ll)) = THE (LTAKE i (THE (LDROP k ll))) := by
  intro ll k i hn
  obtain ⟨xs, hx, _⟩ := _root_.Aux.M15PartA.take_infinite (i+k) ll hn
  obtain ⟨t, ht, hd⟩ := _root_.Aux.M15PartA.take_drop k i ll xs hx
  rw [hx, THE, ht, THE, hd, THE]

/- HOL4: !ll k l. ~LFINITE ll /\ k <= l
  ==> TAKE k (THE (LTAKE l ll)) = THE (LTAKE k ll) -/
theorem TAKE_LTAKE_EQ_LTAKE_LTAKE {α : Type} [Nonempty α] :
    ∀ (ll : llist α) k l, ¬ LFINITE ll ∧ k ≤ l → TAKE k (THE (LTAKE l ll)) = THE (LTAKE k ll) := by
  rintro ll k l ⟨hn, hk⟩
  obtain ⟨xs, hx, _⟩ := _root_.Aux.M15PartA.take_infinite l ll hn
  rw [hx, THE, _root_.Aux.M15PartA.take_truncate k l ll xs hx hk, THE]

/- HOL4: !ls x. FRONT (ls ++ [x]) = ls /\ LAST (ls ++ [x]) = x -/
theorem FRONT_LAST_APPEND {α : Type} [Nonempty α] :
    ∀ (ls : List α) x, FRONT (ls ++ [x]) = ls ∧ LAST (ls ++ [x]) = x := by
  intro ls x
  induction ls with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih => cases xs <;> simp_all [FRONT, LAST]

/- HOL4: ∀pqs k. ~LFINITE pqs ==>
  FRONT (THE (LTAKE (SUC k) pqs)) = THE (LTAKE k pqs)
  /\ LAST (THE (LTAKE (SUC k) pqs)) = THE (LNTH k pqs) -/
theorem LTAKE_FRONT_LNTH_LAST {α : Type} [Nonempty α] :
    ∀ (pqs : llist α) k, ¬ LFINITE pqs → FRONT (THE (LTAKE (Nat.succ k) pqs)) = THE (LTAKE k pqs) ∧
      LAST (THE (LTAKE (Nat.succ k) pqs)) = THE (LNTH k pqs) := by
  intro pqs k hp
  rw [(LTAKE_CONS k pqs (Or.inl hp)).1]
  exact FRONT_LAST_APPEND _ _

/- HOL4: !ll P k. ~LFINITE ll /\ every P ll ==> every P (THE (LDROP k ll)) -/
theorem every_THE_LDROP {α : Type} [Nonempty α] :
    ∀ (ll : llist α) P k, ¬ LFINITE ll ∧ HOL.llist.every P ll → HOL.llist.every P (THE (LDROP k ll)) := by
  rintro ll P k ⟨hn, he⟩ i x hx
  rw [LNTH_THE_DROP i k ll (Or.inl hn)] at hx
  exact he (i+k) x hx

/- HOL4: !pqs k. wf_pqs_inf pqs /\ ~LFINITE pqs ==> wf_pqs (THE (LTAKE k pqs)) -/
theorem wf_pqs_inf_wf_pqs_LTAKE :
    ∀ pqs k, wf_pqs_inf pqs ∧ ¬ LFINITE pqs → wf_pqs (THE (LTAKE k pqs)) := by
  intro pqs k h
  exact every_LTAKE_EVERY' k _ pqs h

/- HOL4: !pqs k. wf_pqs_inf pqs /\ ~LFINITE pqs ==> wf_pqs_inf (THE (LDROP k pqs)) -/
theorem wf_pqs_inf_LDROP :
    ∀ pqs k, wf_pqs_inf pqs ∧ ¬ LFINITE pqs → wf_pqs_inf (THE (LDROP k pqs)) := by
  intro pqs k h
  exact every_THE_LDROP pqs _ k ⟨h.2, h.1⟩

/- HOL4: !pqs k. seq_asc_inf pqs ==> seq_asc (THE (LTAKE k pqs)) -/
theorem seq_asc_inf_seq_asc_LTAKE :
    ∀ pqs k, seq_asc_inf pqs → seq_asc (THE (LTAKE k pqs)) := by
  intro ps k h
  refine ⟨wf_pqs_inf_wf_pqs_LTAKE ps k ⟨h.1, h.2.1⟩, ?_⟩
  rintro i ⟨hi, hk⟩
  have hk' : i < k := by simpa [NOT_LFINITE_LENGTH ps k h.2.1] using hk
  have he := LNTH_EL_LTAKE ps i k ⟨Or.inl h.2.1, hk'⟩
  change has_mg_sol_leq (TAKE i (THE (LTAKE k ps))) _
  rw [TAKE_LTAKE_EQ_LTAKE_LTAKE ps i k ⟨h.2.1, by omega⟩]
  have hh := h.2.2 i hi
  simpa only [he, THE] using hh

/- HOL4: !rs pqs k. sol_seq_inf rs pqs
  ==> sol_seq (THE (LTAKE k rs)) (THE (LTAKE k pqs)) -/
theorem sol_seq_inf_sol_seq_LTAKE :
    ∀ rs pqs k, sol_seq_inf rs pqs → sol_seq (THE (LTAKE k rs)) (THE (LTAKE k pqs)) := by
  intro rs ps k h
  refine ⟨wf_pqs_inf_wf_pqs_LTAKE ps k ⟨h.2.2.2, h.2.2.1⟩, ?_, ?_⟩
  · exact (NOT_LFINITE_LENGTH rs k h.2.1).trans (NOT_LFINITE_LENGTH ps k h.2.2.1).symm
  · intro i hi
    have hklen : (THE (LTAKE k rs)).length = k := NOT_LFINITE_LENGTH rs k h.2.1
    have hi' : i+1 < k := by omega
    have hrs := LNTH_EL_LTAKE rs i k ⟨Or.inl h.2.1, by omega⟩
    have hps := LNTH_EL_LTAKE ps i k ⟨Or.inl h.2.2.1, by omega⟩
    have hrs' := LNTH_EL_LTAKE rs (i+1) k ⟨Or.inl h.2.1, hi'⟩
    have hps' := LNTH_EL_LTAKE ps (i+1) k ⟨Or.inl h.2.2.1, hi'⟩
    simpa only [hrs, hps, hrs', hps', THE] using h.1 i

/- HOL4: !rs pqs i. sol_seq_inf rs pqs
  ==> is_const_or_type (FST (THE (LNTH i pqs))) /\ is_const_or_type (SND (THE (LNTH i pqs))) -/
theorem sol_seq_inf_is_const_or_type :
    ∀ rs pqs i, sol_seq_inf rs pqs →
      is_const_or_type (Prod.fst (THE (LNTH i pqs))) ∧ is_const_or_type (Prod.snd (THE (LNTH i pqs))) := by
  intro rs ps i h
  have hh := (LTAKE_CONS i ps (Or.inl h.2.2.1)).2.2.2
  cases he : LNTH i ps with
  | none => simp [he, IS_SOME] at hh
  | some v => simpa only [he, THE] using h.2.2.2 i v he

/- HOL4: !rs pqs k. sol_seq_inf rs pqs
  ==> sol_seq_inf (THE (LDROP k rs)) (THE (LDROP k pqs)) -/
theorem sol_seq_inf_LDROP :
    ∀ rs pqs k, sol_seq_inf rs pqs → sol_seq_inf (THE (LDROP k rs)) (THE (LDROP k pqs)) := by
  intro rs ps k h
  refine ⟨?_, NOT_LFINITE_LDROP rs k h.2.1, NOT_LFINITE_LDROP ps k h.2.2.1,
    wf_pqs_inf_LDROP ps k ⟨h.2.2.2, h.2.2.1⟩⟩
  intro i
  rw [LNTH_THE_DROP i k rs (Or.inl h.2.1), LNTH_THE_DROP i k ps (Or.inl h.2.2.1),
    LNTH_THE_DROP (i+1) k rs (Or.inl h.2.1), LNTH_THE_DROP (i+1) k ps (Or.inl h.2.2.1)]
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.1 (i+k)

/- HOL4: !pqs rs k dep.
  monotone dep
  /\ composable_dep dep
  /\ every (UNCURRY dep) pqs
  /\ sol_seq_inf rs pqs
  ==>
  has_mg_sol_leq (THE (LTAKE (SUC k) pqs)) (FST (THE (LNTH (SUC k) pqs))) \/
  has_mg_sol_geq (THE (LTAKE (SUC k) pqs)) (FST (THE (LNTH (SUC k) pqs))) -/
theorem leq_geq_monotone_composable_LTAKE :
    ∀ pqs rs k dep, monotone dep ∧ composable_dep dep ∧ HOL.llist.every (UNCURRY dep) pqs ∧
      sol_seq_inf rs pqs →
      has_mg_sol_leq (THE (LTAKE (Nat.succ k) pqs)) (Prod.fst (THE (LNTH (Nat.succ k) pqs))) ∨
      has_mg_sol_geq (THE (LTAKE (Nat.succ k) pqs)) (Prod.fst (THE (LNTH (Nat.succ k) pqs))) := by
  rintro ps rs k dep ⟨hm, hc, hd, hs⟩
  have hr := leq_geq_monotone_composable (THE (LTAKE (k+2) rs)) (THE (LTAKE (k+2) ps)) dep
    ⟨by rw [NOT_LFINITE_LENGTH rs (k+2) hs.2.1]; omega,
      every_LTAKE_EVERY' (k+2) _ ps ⟨hd, hs.2.2.1⟩, hm, hc,
      sol_seq_inf_sol_seq_LTAKE rs ps (k+2) hs⟩
  have hp := LTAKE_FRONT_LNTH_LAST ps (k+1) hs.2.2.1
  simpa only [hp.1, hp.2] using hr

/- HOL4: !ll. ~LFINITE ll ==> !n. ?y. LNTH n ll = SOME y -/
theorem NOT_LFINITE_LNTH {α : Type} [Nonempty α] :
    ∀ (ll : llist α), ¬ LFINITE ll → ∀ n, ∃ y, LNTH n ll = some y := by
  intro ll h n
  have hh := (LTAKE_CONS n ll (Or.inl h)).2.2.2
  cases he : LNTH n ll with
  | none => simp [he, IS_SOME] at hh
  | some y => exact ⟨y, rfl⟩

/- HOL4: ∀P. (∃n. P n) <=> ∃n. P n ∧ (0 < n ==> ~P (PRE n)) -/
theorem WOP_NOT_PRE_eq :
    ∀ (P : Nat → Prop), (∃ n, P n) ↔ ∃ n, P n ∧ (0 < n → ¬ P (PRE n)) := by
  intro P
  constructor
  · intro h
    obtain ⟨n, hn, hm⟩ := (WOP_eq P).mp h
    exact ⟨n, hn, fun hp => hm _ (by unfold PRE; omega)⟩
  · rintro ⟨n, hn, _⟩
    exact ⟨n, hn⟩

/- HOL4: !pqs rs dep i.
  has_mg_sol_leq (TAKE i pqs) (FST (EL i pqs))
  /\ mg_sol_seq rs (TAKE i pqs)
  /\ LENGTH pqs = SUC i
  /\ EVERY (UNCURRY dep) pqs
  /\ wf_pqs pqs
  /\ monotone dep
  ==>
  ?rs'. mg_sol_seq rs' pqs
    /\ !j. j < i ==> equiv_ts_on (EL j rs') (EL j rs) (FV (FST (EL j pqs))) -/
theorem mg_sol_seq_leq_SUC_equiv_ts_on :
    ∀ pqs rs dep i, has_mg_sol_leq (TAKE i pqs) (Prod.fst (EL i pqs)) ∧ mg_sol_seq rs (TAKE i pqs) ∧
      LENGTH pqs = Nat.succ i ∧ EVERY (UNCURRY dep) pqs ∧ wf_pqs pqs ∧ monotone dep →
      ∃ rs', mg_sol_seq rs' pqs ∧ ∀ j, j < i → equiv_ts_on (EL j rs') (EL j rs) (FV (Prod.fst (EL j pqs))) := by
  rintro ps rs dep i ⟨hleq,hr,hlen,hd,hw,hm⟩
  have hl : ps.length = i+1 := hlen
  have htake : (TAKE i ps).length = i := by simp [TAKE,hl]
  have hrs : rs.length = i := hr.1.2.1.trans htake
  have hip : 0 < i := by
    obtain ⟨ts,ht,_,hn,_⟩ := hleq
    have hts : ts.length = i := ht.1.2.1.trans htake
    omega
  have hdp : EVERY (UNCURRY dep) (TAKE i ps) := (_root_.Aux.M15PartA.every_mem _ _).mpr
    (fun x hx => (_root_.Aux.M15PartA.every_mem _ _).mp hd x (List.mem_of_mem_take hx))
  have hi := has_mg_sol_leq_imp (TAKE i ps) (EL i ps).1 rs dep ⟨hleq,hr,hm,hdp⟩
  obtain ⟨_,_,s,hs⟩ := (is_instance_LR_eq _ _).mp hi
  have hwi := (_root_.Aux.M15PartA.every_mem _ _).mp hw (EL i ps)
    (_root_.Aux.M15PartA.el_mem ps i (by omega))
  have hmg := mg_sol_ext_leq rs (TAKE i ps) (EL i ps).1 (EL i ps).2 s dep
    ⟨hr,by change 0 < rs.length; omega,hdp,hm,hs,by exact ⟨hwi,trivial⟩⟩
  have hps := _root_.Aux.M15PartA.take_append_el i ps hl
  have hmg' : mg_sol_seq (rs ++ [s]) ps := by simpa only [← hps] using hmg
  refine ⟨rs ++ [s],hmg',?_⟩
  intro j hj
  rw [_root_.Aux.M15PartA.el_append_left rs [s] j (by omega)]
  exact equiv_ts_on_refl _ _

/- HOL4: !pqs rs dep k.
  EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ wf_pqs pqs
  /\ 0 < LENGTH pqs /\ k <= LENGTH pqs
  /\ (∀i. k <= i /\ i < LENGTH pqs ==> has_mg_sol_leq (TAKE i pqs) (FST (EL i pqs)))
  /\ mg_sol_seq rs (TAKE k pqs)
  ==>
  ?rs'. mg_sol_seq rs' pqs
    /\ !i. i < k ==> equiv_ts_on (EL i rs') (EL i rs) (FV (FST (EL i pqs))) -/
theorem mg_sol_seq_leq_equiv_ts_on :
    ∀ pqs rs dep k, EVERY (UNCURRY dep) pqs ∧ monotone dep ∧ wf_pqs pqs ∧ 0 < LENGTH pqs ∧ k ≤ LENGTH pqs ∧
      (∀ i, k ≤ i ∧ i < LENGTH pqs → has_mg_sol_leq (TAKE i pqs) (Prod.fst (EL i pqs))) ∧
      mg_sol_seq rs (TAKE k pqs) → ∃ rs', mg_sol_seq rs' pqs ∧ ∀ i, i < k →
      equiv_ts_on (EL i rs') (EL i rs) (FV (Prod.fst (EL i pqs))) := by
  rintro ps rs dep k ⟨hd,hm,hw,hn,hk,hle,hr⟩
  have hk' : k ≤ ps.length := hk
  have haux : ∀ d, k+d ≤ ps.length →
      ∃ ts, mg_sol_seq ts (TAKE (k+d) ps) ∧
        ∀ i, i < k → equiv_ts_on (EL i ts) (EL i rs) (FV (EL i ps).1) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨rs,hr,fun i _ => equiv_ts_on_refl _ _⟩
    | succ d ih =>
      intro hbound
      obtain ⟨ts,ht,he⟩ := ih (by omega)
      have htlen : (TAKE (k+d+1) ps).length = k+d+1 := by simp [TAKE]; omega
      have htt : TAKE (k+d) (TAKE (k+d+1) ps) = TAKE (k+d) ps := by
        simp [TAKE,List.take_take,Nat.min_eq_left (by omega : k+d ≤ k+d+1)]
      have hel := _root_.Aux.M15PartA.el_take ps (k+d) (k+d+1) (by omega)
      have hdp : EVERY (UNCURRY dep) (TAKE (k+d+1) ps) :=
        (_root_.Aux.M15PartA.every_mem _ _).mpr
          (fun p hp => (_root_.Aux.M15PartA.every_mem _ _).mp hd p (List.mem_of_mem_take hp))
      have hwp : wf_pqs (TAKE (k+d+1) ps) :=
        (_root_.Aux.M15PartA.every_mem _ _).mpr
          (fun p hp => (_root_.Aux.M15PartA.every_mem _ _).mp hw p (List.mem_of_mem_take hp))
      obtain ⟨us,hu,heu⟩ := mg_sol_seq_leq_SUC_equiv_ts_on (TAKE (k+d+1) ps) ts dep (k+d)
        ⟨by simpa only [htt,hel] using hle (k+d) ⟨by omega,by change k+d < ps.length; omega⟩,
          by simpa only [htt] using ht,htlen,hdp,hwp,hm⟩
      refine ⟨us,hu,?_⟩
      intro i hi
      have hfirst := heu i (by omega)
      rw [_root_.Aux.M15PartA.el_take ps i (k+d+1) (by omega)] at hfirst
      exact equiv_ts_on_trans _ _ _ _ ⟨hfirst,he i hi⟩
  obtain ⟨ts,ht,he⟩ := haux (ps.length-k) (by omega)
  exact ⟨ts,by simpa [TAKE,Nat.add_sub_of_le hk'] using ht,he⟩

/- HOL4: !pqs rs dep k.
  EVERY (UNCURRY dep) pqs
  /\ monotone dep
  /\ wf_pqs pqs
  /\ 0 < LENGTH pqs /\ k <= LENGTH pqs
  /\ (∀i. k <= i /\ i < LENGTH pqs ==> has_mg_sol_leq (TAKE i pqs) (FST (EL i pqs)))
  /\ mg_sol_seq rs (TAKE k pqs)
  /\ 0 < k
  ==>
  ?rs'. mg_sol_seq rs' pqs
    /\ (!i. i < k ==> equiv_ts_on (EL i rs') (EL i rs) (FV (FST (EL i pqs))))
    /\ type_size_LR (LR_TYPE_SUBST (HD rs) (FST $ HD pqs))
     = type_size_LR (LR_TYPE_SUBST (HD rs') (FST $ HD pqs))
    /\ LENGTH (FV $ LR_TYPE_SUBST (HD rs) (FST $ HD pqs))
     = LENGTH (FV $ LR_TYPE_SUBST (HD rs') (FST $ HD pqs)) -/
theorem mg_sol_seq_leq_equiv_ts_on' :
    ∀ pqs rs dep k, EVERY (UNCURRY dep) pqs ∧ monotone dep ∧ wf_pqs pqs ∧ 0 < LENGTH pqs ∧ k ≤ LENGTH pqs ∧
      (∀ i, k ≤ i ∧ i < LENGTH pqs → has_mg_sol_leq (TAKE i pqs) (Prod.fst (EL i pqs))) ∧
      mg_sol_seq rs (TAKE k pqs) ∧ 0 < k → ∃ rs', mg_sol_seq rs' pqs ∧ (∀ i, i < k →
        equiv_ts_on (EL i rs') (EL i rs) (FV (Prod.fst (EL i pqs)))) ∧
    type_size_LR (LR_TYPE_SUBST (HD rs) (Prod.fst (HD pqs))) =
        type_size_LR (LR_TYPE_SUBST (HD rs') (Prod.fst (HD pqs))) ∧
      LENGTH (FV (LR_TYPE_SUBST (HD rs) (Prod.fst (HD pqs)))) =
        LENGTH (FV (LR_TYPE_SUBST (HD rs') (Prod.fst (HD pqs)))) := by
  rintro ps rs dep k ⟨hd, hm, hw, hn, hk, hle, hmg, hk0⟩
  obtain ⟨ts, ht, he⟩ := mg_sol_seq_leq_equiv_ts_on ps rs dep k ⟨hd, hm, hw, hn, hk, hle, hmg⟩
  have hp : is_const_or_type (HD ps).1 :=
    ((_root_.Aux.M15PartA.every_mem _ _).mp hw (HD ps) (_root_.Aux.M15PartA.el_mem ps 0 hn)).1
  have he0 := he 0 hk0
  change equiv_ts_on (HD ts) (HD rs) (FV (HD ps).1) at he0
  obtain ⟨s, hs, hh⟩ := (equiv_ts_on_FV _ _ _ hp).mp he0
  have hp' := LR_TYPE_SUBST_type_preserving (HD ps).1 (HD rs) hp
  refine ⟨ts, ht, he, ?_, ?_⟩
  · rw [hh, var_renaming_type_size_LR s _ ⟨hp', hs⟩]
  · rw [hh, var_renaming_FV_LENGTH _ s ⟨hp', hs⟩]

/- HOL4: !dep pqs rs. monotone dep
  /\ composable_dep dep
  /\ sol_seq_inf rs pqs
  /\ every (UNCURRY dep) pqs
  /\ (?k. seq_k_asc_inf k pqs)
    ==> ?k. seq_asc_inf (THE (LDROP k pqs)) -/
theorem seq_k_asc_inf_seq_k_asc_inf_LDROP :
    ∀ dep pqs rs, monotone dep ∧ composable_dep dep ∧ sol_seq_inf rs pqs ∧ HOL.llist.every (UNCURRY dep) pqs ∧
      (∃ k, seq_k_asc_inf k pqs) → ∃ k, seq_asc_inf (THE (LDROP k pqs)) := by
  rintro dep ps rs ⟨hm, hc, hs, hd, k, hk⟩
  have hfinite : ∀ us qs, path_starting_at dep 0 us qs → seq_asc qs := by
    intro us qs hp
    have hsol : sol_seq us qs := by simpa only [List.drop_zero] using hp.2.2.2.2.2
    have hl : us.length = qs.length := hp.2.2.1
    refine ⟨hp.1, ?_⟩
    rintro i ⟨hi, hilt⟩
    have hip := path_starting_at_shorten 0 i us qs dep ⟨hi, Nat.le_of_lt hilt, hp⟩
    have hmg := path_starting_at_0_mg_sol (TAKE i us) (TAKE i qs) dep ⟨hm, hip⟩
    have hw := sol_seq_is_const_or_type us qs i ⟨hsol, hilt⟩
    have htlen : (TAKE i us).length = i := by
      simp only [TAKE, List.length_take, Nat.min_eq_left (by omega : i ≤ us.length)]
    have hpilen : (TAKE i qs).length = i := by
      simp only [TAKE, List.length_take, Nat.min_eq_left (Nat.le_of_lt hilt)]
    have hlastR : LAST (TAKE i us) = EL (i-1) us := by
      rw [_root_.Aux.M15PartA.last_el _ (by intro he; simp only [he, List.length_nil] at htlen; omega), htlen]
      exact _root_.Aux.M15PartA.el_take us (i-1) i (by omega)
    have hlastP : LAST (TAKE i qs) = EL (i-1) qs := by
      rw [_root_.Aux.M15PartA.last_el _ (by intro he; simp only [he, List.length_nil] at hpilen; omega), hpilen]
      exact _root_.Aux.M15PartA.el_take qs (i-1) i (by omega)
    refine ⟨TAKE i us, hmg, hw.1, by change 0 < (TAKE i us).length; omega, ?_⟩
    rw [hlastR, hlastP]
    have hnext := hsol.2.2 (i-1) (by change i-1+1 < us.length; omega)
    rw [show i-1+1 = i by omega] at hnext
    exact (is_instance_LR_eq _ _).mpr
      ⟨LR_TYPE_SUBST_type_preserving _ _ (sol_seq_is_const_or_type us qs (i-1)
          ⟨hsol, by change i-1 < qs.length; omega⟩).2,
        hw.1, EL i us, hnext.symm⟩
  let m := k+1
  have hm0 : 0 < m := by dsimp [m]; omega
  have hnp : ¬ LFINITE ps := hs.2.2.1
  have hbase : sol_seq (THE (LTAKE m rs)) (THE (LTAKE m ps)) := sol_seq_inf_sol_seq_LTAKE rs ps m hs
  have hbd := every_LTAKE_EVERY' m (UNCURRY dep) ps ⟨hd, hnp⟩
  obtain ⟨ts, j, ht, hp⟩ := mg_sol_exists (THE (LTAKE m rs)) (THE (LTAKE m ps)) dep
    ⟨by rw [NOT_LFINITE_LENGTH rs m hs.2.1]; exact hm0, hbase, hbd, hm, hc⟩
  have htl : ts.length = m := ht.1.2.1.trans (NOT_LFINITE_LENGTH ps m hnp)
  have hj : j < m := by have hh := hp.2.1; omega
  refine ⟨j, wf_pqs_inf_LDROP ps j ⟨hs.2.2.2, hnp⟩, NOT_LFINITE_LDROP ps j hnp, ?_⟩
  intro i hi
  let n := m+j+i+1
  have hmn : m ≤ n := by dsimp [n]; omega
  have hji : j+i < n := by dsimp [n]; omega
  have hjn : j < n := by omega
  let qs := THE (LTAKE n ps)
  have hqn : qs.length = n := NOT_LFINITE_LENGTH ps n hnp
  have htq : TAKE m qs = THE (LTAKE m ps) := TAKE_LTAKE_EQ_LTAKE_LTAKE ps m n ⟨hnp, hmn⟩
  have hdq := every_LTAKE_EVERY' n (UNCURRY dep) ps ⟨hd, hnp⟩
  have hwq := wf_pqs_inf_wf_pqs_LTAKE ps n ⟨hs.2.2.2, hnp⟩
  have hle : ∀ l, m ≤ l ∧ l < LENGTH qs → has_mg_sol_leq (TAKE l qs) (EL l qs).1 := by
    rintro l ⟨hml, hln⟩
    have hln' : l < n := by change l < qs.length at hln; omega
    have hh := hk.2.2 l (by dsimp [m] at hml; omega)
    rw [LNTH_EL_LTAKE ps l n ⟨Or.inl hnp, hln'⟩] at hh
    change has_mg_sol_leq (TAKE l (THE (LTAKE n ps))) _
    rw [TAKE_LTAKE_EQ_LTAKE_LTAKE ps l n ⟨hnp, Nat.le_of_lt hln'⟩]
    simpa only [THE] using hh
  obtain ⟨us, hu, he⟩ := mg_sol_seq_leq_equiv_ts_on qs ts dep m
    ⟨hdq, hm, hwq, by change 0 < qs.length; omega,
      by change m ≤ qs.length; omega, hle, by simpa only [htq] using ht⟩
  have hult : us.length = n := hu.1.2.1.trans hqn
  have hbasej : EL j (THE (LTAKE m ps)) = EL j qs := by
    rw [← htq]
    exact _root_.Aux.M15PartA.el_take qs j m hj
  have hstart : equiv_ts_on [] (EL j us) (FV (EL j qs).1) := by
    have hold := hp.2.2.2.2.1
    rw [hbasej] at hold
    exact equiv_ts_on_trans _ _ _ _ ⟨hold, (equiv_ts_on_symm _ _ _).mp (he j hj)⟩
  have hpath : path_starting_at dep j us qs :=
    ⟨hu.1.1, by omega, hu.1.2.1,
      (_root_.Aux.M15PartA.every_mem _ _).mpr
        (fun x hx => (_root_.Aux.M15PartA.every_mem _ _).mp hdq x (List.mem_of_mem_drop hx)),
      hstart, sol_seq_DROP us qs j ⟨hu.1, by change j ≤ us.length; omega⟩⟩
  have hasc := hfinite (DROP j us) (DROP j qs) (path_starting_at_0 j us qs dep hpath)
  have hile : i < LENGTH (DROP j qs) := by simp only [DROP, LENGTH, List.length_drop, hqn]; omega
  have hresult := hasc.2 i ⟨hi, hile⟩
  have htake : TAKE i (DROP j qs) = THE (LTAKE i (THE (LDROP j ps))) := by
    rw [← DROP_LTAKE_EQ_LTAKE_LDROP ps j i hnp,
      ← TAKE_LTAKE_EQ_LTAKE_LTAKE ps (i+j) n ⟨hnp, by omega⟩]
    change (qs.drop j).take i = (qs.take (i+j)).drop j
    simp only [List.drop_take, Nat.add_sub_cancel]
  change has_mg_sol_leq (TAKE i (DROP j qs)) (EL i (DROP j qs)).1 at hresult
  rw [htake, _root_.Aux.M15PartA.el_drop] at hresult
  rw [LNTH_THE_DROP i j ps (Or.inl hnp),
    show i+j = j+i from Nat.add_comm _ _, LNTH_EL_LTAKE ps (j+i) n ⟨Or.inl hnp, hji⟩]
  exact hresult

/- HOL4: !rs pqs dep. mg_sol_seq rs (FRONT pqs)
    /\ wf_pqs pqs
    /\ monotone dep
    /\ EVERY (UNCURRY dep) pqs
    /\ has_mg_sol_geq (FRONT pqs) (FST (LAST pqs))
    /\ ~has_mg_sol_leq (FRONT pqs) (FST (LAST pqs))
    /\ 1 < LENGTH pqs
    ==> ?rs'. mg_sol_seq rs' pqs
      /\ sol_seq_measure (LR_TYPE_SUBST (HD rs) (FST $ EL 0 pqs)) (LR_TYPE_SUBST (HD rs') (FST $ HD pqs)) -/
theorem mg_sol_ext_geq_NOT_leq_measure :
    ∀ rs pqs dep, mg_sol_seq rs (FRONT pqs) ∧ wf_pqs pqs ∧ monotone dep ∧ EVERY (UNCURRY dep) pqs ∧
      has_mg_sol_geq (FRONT pqs) (Prod.fst (LAST pqs)) ∧
      ¬ (has_mg_sol_leq (FRONT pqs) (Prod.fst (LAST pqs))) ∧ 1 < LENGTH pqs →
      ∃ rs', mg_sol_seq rs' pqs ∧
      sol_seq_measure (LR_TYPE_SUBST (HD rs) (Prod.fst (EL 0 pqs)))
        (LR_TYPE_SUBST (HD rs') (Prod.fst (HD pqs))) := by
  rintro rs ps dep ⟨hr, hw, hm, hd, hge, hnle, hn⟩
  have hlen : 1 < ps.length := hn
  have hne : ps ≠ [] := by intro he; simp [he] at hlen
  let n := ps.length-1
  have hnp : 0 < n := by dsimp [n]; omega
  have hnlt : n < ps.length := by dsimp [n]; omega
  have hfront : FRONT ps = TAKE n ps := FRONT_TAKE_PRE ps (by cases ps <;> simp_all [NULL])
  have hflen : (FRONT ps).length = n := by
    rw [hfront]
    simp only [TAKE, List.length_take, Nat.min_eq_left (Nat.le_of_lt hnlt)]
  have hrl : rs.length = n := hr.1.2.1.trans hflen
  have hdp : EVERY (UNCURRY dep) (FRONT ps) :=
    EVERY_FRONT ps (UNCURRY dep) ⟨by cases ps <;> simp_all [NULL], hd⟩
  have hi := has_mg_sol_geq_imp (FRONT ps) (LAST ps).1 rs dep ⟨hge, hr, hm, hdp⟩
  obtain ⟨_, _, s, hs⟩ := (is_instance_LR_eq _ _).mp hi
  have hnot : ¬ is_instance_LR (LAST ps).1 (LR_TYPE_SUBST (LAST rs) (LAST (FRONT ps)).2) := by
    intro h
    exact hnle ⟨rs, hr, ((_root_.Aux.M15PartA.every_mem _ _).mp hw (LAST ps)
      (_root_.Aux.M15PartA.last_mem ps hne)).1, by change 0 < rs.length; omega, h⟩
  have hlast := (_root_.Aux.M15PartA.every_mem _ _).mp hw (LAST ps) (_root_.Aux.M15PartA.last_mem ps hne)
  have hdl := (_root_.Aux.M15PartA.every_mem _ _).mp hd (LAST ps) (_root_.Aux.M15PartA.last_mem ps hne)
  obtain ⟨v, hv, hmeasure⟩ := mg_sol_ext_geq_NOT_leq rs (FRONT ps) (LAST ps).1 (LAST ps).2 s dep
    ⟨hr, by change 0 < rs.length; omega, hdp, hm, hs.symm, hnot, ⟨hlast, trivial⟩, hdl⟩
  have happ : FRONT ps ++ [LAST ps] = ps := by
    rw [hfront, _root_.Aux.M15PartA.last_el ps hne]
    exact (_root_.Aux.M15PartA.take_append_el n ps (by dsimp [n]; omega)).symm
  let vs := MAP (fun s => MAP (PAIR_MAP (TYPE_SUBST v) I) s ++ v) rs ++ [[]]
  refine ⟨vs, by simpa only [happ] using hv, ?_⟩
  have hhd : HD vs = MAP (PAIR_MAP (TYPE_SUBST v) I) (HD rs) ++ v := by
    cases rs with
    | nil => simp only [List.length_nil] at hrl; omega
    | cons a rs => rfl
  have he0 : EL 0 (FRONT ps) = HD ps := by
    rw [hfront]
    exact _root_.Aux.M15PartA.el_take ps 0 n hnp
  rw [he0] at hmeasure
  simpa only [EL, hhd] using hmeasure

/- HOL4: !P. (!k:num. ?k':num. P k k')
  /\ (!k i. P k i ==> k < i)
  ==> ?g. P 0 (g 0) /\ 0 < g 0 /\
  !k. P (g k) (g (SUC k)) /\ (!j. j < g (SUC k) ==> ~P (g k) j) -/
theorem monotone_subsequence :
    ∀ (P : Nat → Nat → Prop), (∀ k, ∃ k', P k k') ∧ (∀ k i, P k i → k < i) →
      ∃ (g : Nat → Nat), P 0 (g 0) ∧ 0 < g 0 ∧ ∀ k, P (g k) (g (Nat.succ k)) ∧ ∀ j, j < g (Nat.succ k) →
      ¬ P (g k) j := by
  rintro P ⟨hex, hlt⟩
  have hs : ∀ k, ∃ i, P k i ∧ ∀ j, j < i → ¬ P k j := fun k => (WOP_eq (P k)).mp (hex k)
  let f : Nat → Nat := fun k => Classical.choose (hs k)
  have hf : ∀ k, P k (f k) ∧ ∀ j, j < f k → ¬ P k j := fun k => Classical.choose_spec (hs k)
  let g : Nat → Nat := fun n => Nat.rec (f 0) (fun _ prev => f prev) n
  refine ⟨g, (hf 0).1, hlt 0 (f 0) (hf 0).1, ?_⟩
  intro k
  exact hf (g k)

end holSyntaxCyclicity
namespace Aux.M15PartA
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar holSyntaxCyclicity

/-- Weight of the `i`-th substitution of an infinite solution on the variables of its node. -/
def pos_weight (rs : llist Subst) (ps : llist (Node × Node)) (i : Nat) : Nat :=
  weight (THE (LNTH i rs)) (FV (THE (LNTH i ps)).1)

/-- A solution whose first weight is minimal is ascending: a strict extension would lose weight. -/
theorem min_weight_ascending (rs : llist Subst) (ps : llist (Node × Node)) (dep : Node → Node → Prop)
    (hm : monotone dep) (hc : composable_dep dep) (hd : HOL.llist.every (UNCURRY dep) ps)
    (hs : sol_seq_inf rs ps) (hmin : ∀ i, pos_weight rs ps 0 ≤ pos_weight rs ps i) :
    seq_asc_inf ps := by
  refine ⟨hs.2.2.2, hs.2.2.1, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  let P := THE (LTAKE (k+1) ps)
  let R := THE (LTAKE (k+1) rs)
  have hPl : P.length = k+1 := NOT_LFINITE_LENGTH ps (k+1) hs.2.2.1
  have hRl : R.length = k+1 := NOT_LFINITE_LENGTH rs (k+1) hs.2.1
  have hsol : sol_seq R P := sol_seq_inf_sol_seq_LTAKE rs ps (k+1) hs
  have hdP : EVERY (UNCURRY dep) P := every_LTAKE_EVERY' (k+1) _ ps ⟨hd, hs.2.2.1⟩
  have hPn : ∀ i, i < k+1 → THE (LNTH i ps) = EL i P := by
    intro i hi
    rw [LNTH_EL_LTAKE ps i (k+1) ⟨Or.inl hs.2.2.1, hi⟩]; rfl
  have hRn : ∀ i, i < k+1 → THE (LNTH i rs) = EL i R := by
    intro i hi
    rw [LNTH_EL_LTAKE rs i (k+1) ⟨Or.inl hs.2.1, hi⟩]; rfl
  obtain ⟨ts, _, ht, _⟩ := mg_sol_exists R P dep
    ⟨by change 0 < R.length; omega, hsol, hdP, hm, hc⟩
  have htl : ts.length = k+1 := ht.1.2.1.trans hPl
  let p := (THE (LNTH (k+1) ps)).1
  let ρ := THE (LNTH (k+1) rs)
  have hwp : is_const_or_type p := (sol_seq_inf_is_const_or_type rs ps (k+1) hs).1
  have hwk := sol_seq_is_const_or_type ts P k ⟨ht.1, by change k < P.length; omega⟩
  have hw0 := (sol_seq_is_const_or_type ts P 0 ⟨ht.1, by change 0 < P.length; omega⟩).1
  let E := LR_TYPE_SUBST (EL k ts) (EL k P).2
  have hwE : is_const_or_type E := LR_TYPE_SUBST_type_preserving _ _ hwk.2
  have hlast : LR_TYPE_SUBST (LAST ts) (LAST P).2 = E := by
    rw [last_el ts (by intro h; simp [h] at htl), last_el P (by intro h; rw [h] at hPl; simp at hPl),
      htl, hPl, Nat.add_sub_cancel]
  rcases leq_geq_monotone_composable_LTAKE ps rs k dep ⟨hm, hc, hd, hs⟩ with h | hge
  · exact h
  have hge' := has_mg_sol_geq_imp P p ts dep ⟨hge, ht, hm, hdP⟩
  rw [hlast] at hge'
  obtain ⟨_, _, s, hsE⟩ := (is_instance_LR_eq _ _).mp hge'
  by_cases hinv : invertible_on s (FV E)
  · obtain ⟨u, hu⟩ := (invertible_on_FV E s hwE).mp hinv
    rw [hsE] at hu
    exact ⟨ts, ht, hwp, by omega, by
      change is_instance_LR p (LR_TYPE_SUBST (LAST ts) (LAST P).2)
      rw [hlast]
      exact (is_instance_LR_eq _ _).mpr ⟨hwE, hwp, u, hu⟩⟩
  exfalso
  obtain ⟨es, _, hfac⟩ := ht.2 R hsol
  have hagree := factor_agree ts R es P dep ht.1 hsol hdP hm hfac 0 k (Nat.zero_le _) (by omega)
  -- the last factor sends `E` to the instance of `p`
  have hq := equal_ts_on_subset _ _ _ _ ⟨hfac k (by omega),
    FV_SND_SUBSET_FST dep P k ⟨hdP, hm, by change k < P.length; omega⟩⟩
  have h1 : LR_TYPE_SUBST (EL k es) E = LR_TYPE_SUBST (EL k R) (EL k P).2 :=
    (LR_TYPE_SUBST_compose _ _ _ hwk.2).trans ((equal_ts_on_FV _ _ _ hwk.2).mp hq)
  have h2 : LR_TYPE_SUBST (EL k R) (EL k P).2 = LR_TYPE_SUBST ρ p := by
    have := hs.1 k
    rwa [hRn k (by omega), hPn k (by omega)] at this
  have h3 : equal_ts_on (s.map (Prod.map (TYPE_SUBST ρ) id) ++ ρ) (EL 0 es) (FV E) := by
    refine equal_ts_on_trans _ (EL k es) _ _ ⟨?_, (equal_ts_on_symm _ _ _).mp hagree⟩
    apply (equal_ts_on_FV _ _ _ hwE).mpr
    exact (LR_TYPE_SUBST_compose _ _ _ hwE).symm.trans
      ((congrArg (LR_TYPE_SUBST ρ) hsE).trans (h1.trans h2).symm)
  have hnd (x : Node) (hx : is_const_or_type x) : (FV x).Nodup :=
    (_root_.Aux.ALL_DISTINCT_iff _).mp (FV_ALL_DISTINCT x hx)
  have w1 : weight ρ (FV p) < weight (EL 0 es) (FV E) := by
    apply weight_lt ρ s (EL 0 es) (FV E) (FV p) (hnd p hwp) ?_ ?_
      (fun h => hinv ((invertible_on_eq' s (FV E)).mpr h))
    · intro w hw
      have hw' : LIST_TO_SET (FV (LR_TYPE_SUBST s E)) w := by rw [hsE]; exact hw
      rw [FV_LR_TYPE_SUBST E s hwE] at hw'
      exact hw'
    · intro v hv
      rw [TYPE_SUBST_compose]
      exact h3 v hv
  let A := LR_TYPE_SUBST (EL 0 ts) (EL 0 P).1
  have hwA : is_const_or_type A := LR_TYPE_SUBST_type_preserving _ _ hw0
  have w2 : weight (EL 0 es) (FV E) ≤ weight (EL 0 es) (FV A) :=
    sum_sub _ _ _ (hnd E hwE) (sol_seq_FV_LR_TYPE_SUBST_SND_j_FST_i P ts dep 0 k
      ⟨hm, hdP, ht.1, Nat.zero_le _, by change k < P.length; omega⟩)
  have w3 : weight (EL 0 es) (FV A) ≤ weight (EL 0 R) (FV (EL 0 P).1) := by
    apply weight_le (EL 0 es) (EL 0 ts) (EL 0 R) (FV (EL 0 P).1) (FV A) (hnd A hwA)
    · intro w hw
      have hw' : LIST_TO_SET (FV A) w := hw
      rw [FV_LR_TYPE_SUBST _ _ hw0] at hw'
      exact hw'
    · intro v hv
      rw [TYPE_SUBST_compose]
      exact hfac 0 (by omega) v hv
  have hbound := hmin (k+1)
  simp only [pos_weight, hRn 0 (by omega), hPn 0 (by omega)] at hbound
  change weight (EL 0 R) (FV (EL 0 P).1) ≤ weight ρ (FV p) at hbound
  omega

theorem ascending_suffix_from (rs : llist Subst) (ps : llist (Node × Node)) (dep : Node → Node → Prop)
    (hm : monotone dep) (hc : composable_dep dep) (hd : HOL.llist.every (UNCURRY dep) ps)
    (hs : sol_seq_inf rs ps) (n : Nat) : ∃ k, n ≤ k ∧ seq_asc_inf (THE (LDROP k ps)) := by
  obtain ⟨w, ⟨k, hk, hw⟩, hmin⟩ := (WOP_eq (fun w => ∃ k, n ≤ k ∧ pos_weight rs ps k = w)).mp
    ⟨_, n, Nat.le_refl _, rfl⟩
  refine ⟨k, hk, min_weight_ascending (THE (LDROP k rs)) (THE (LDROP k ps)) dep hm hc
    (every_THE_LDROP ps _ k ⟨hs.2.2.1, hd⟩) (sol_seq_inf_LDROP rs ps k hs) ?_⟩
  intro i
  simp only [pos_weight, LNTH_THE_DROP _ k rs (Or.inl hs.2.1), LNTH_THE_DROP _ k ps (Or.inl hs.2.2.1),
    Nat.zero_add]
  change pos_weight rs ps k ≤ pos_weight rs ps (i+k)
  apply Nat.le_of_not_lt
  intro hlt
  exact hmin _ (hw ▸ hlt) ⟨i+k, by omega, rfl⟩

end Aux.M15PartA
namespace holSyntaxCyclicity
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar

/- HOL4: !rs pqs dep.
  monotone dep
  /\ composable_dep dep
  /\ every (UNCURRY dep) pqs
  /\ sol_seq_inf rs pqs
  ==> ?k. seq_asc_inf (THE (LDROP k pqs)) -/
theorem ascending_infinite_suffix :
    ∀ rs pqs dep, monotone dep ∧ composable_dep dep ∧ HOL.llist.every (UNCURRY dep) pqs ∧ sol_seq_inf rs pqs →
      ∃ k, seq_asc_inf (THE (LDROP k pqs)) := by
  rintro rs ps dep ⟨hm, hc, hd, hs⟩
  obtain ⟨k, _, hk⟩ := _root_.Aux.M15PartA.ascending_suffix_from rs ps dep hm hc hd hs 0
  exact ⟨k, hk⟩

/- HOL4: !s ll. ~LFINITE ll
  /\ FINITE s
  /\ every s ll
  ==> ?k. !i. k < i ==> ?n. i < n /\ LNTH i ll = LNTH n ll -/
theorem finite_repeats {α : Type} [Nonempty α] :
    ∀ (s : HOL.set α) (ll : llist α), ¬ LFINITE ll ∧ FINITE s ∧ HOL.llist.every s ll → ∃ k, ∀ i, k < i →
      ∃ n, i < n ∧ LNTH i ll = LNTH n ll := by
  rintro s ll ⟨hn,hfin,hevery⟩
  let gone := fun x => ∃ k : Nat, ∀ i, k < i → LNTH i ll ≠ some x
  have hbound : ∀ t : HOL.set α, FINITE t →
      ∃ k : Nat, ∀ x, t x → gone x → ∀ i, k < i → LNTH i ll ≠ some x := by
    intro t ht
    induction ht with
    | empty => exact ⟨0,by intro x hx; exact False.elim hx⟩
    | insert a t ht ih =>
      obtain ⟨k,hk⟩ := ih
      by_cases ha : gone a
      · obtain ⟨j,hj⟩ := ha
        refine ⟨max k j,?_⟩
        intro x hx hg i hi
        rcases hx with rfl | hx
        · exact hj i (by omega)
        · exact hk x hx hg i (by omega)
      · refine ⟨k,?_⟩
        intro x hx hg i hi
        rcases hx with rfl | hx
        · exact False.elim (ha hg)
        · exact hk x hx hg i hi
  obtain ⟨k,hk⟩ := hbound s hfin
  refine ⟨k,?_⟩
  intro i hi
  obtain ⟨x,hx⟩ := NOT_LFINITE_LNTH ll hn i
  apply Classical.byContradiction
  intro hrep
  have hg : gone x := ⟨i,by
    intro n hn he
    exact hrep ⟨n,hn,hx.trans he.symm⟩⟩
  exact hk x (hevery i x hx) hg i hi hx

/- HOL4: dependency ctxt p q ==>
  is_const_or_type p /\ is_const_or_type q /\
  (ISR p ==> welltyped $ OUTR p) /\ (ISR q ==> welltyped $ OUTR q) -/
theorem dependency_props (ctxt : List update) (p q : Node) :
    dependency ctxt p q → is_const_or_type p ∧ is_const_or_type q ∧ (ISR p → welltyped (OUTR p)) ∧ (ISR q →
        welltyped (OUTR q)) := by
  intro h
  have hw : is_const_or_type p ∧ is_const_or_type q := by
    cases h with
    | cc _ _ _ hc =>
      obtain ⟨n, t, he⟩ := allCInsts_is_Const _ _ hc
      subst he
      exact ⟨True.intro, True.intro⟩
    | ct => exact ⟨True.intro, True.intro⟩
    | tt => exact ⟨True.intro, True.intro⟩
    | tc _ hc =>
      obtain ⟨n, t, he⟩ := allCInsts_is_Const _ _ hc
      subst he
      exact ⟨True.intro, True.intro⟩
    | nc => exact ⟨True.intro, True.intro⟩
    | nt => exact ⟨True.intro, True.intro⟩
    | ar _ _ _ _ _ hz => rcases hz with rfl | rfl <;> exact ⟨True.intro, True.intro⟩
  exact ⟨hw.1, hw.2, _root_.Aux.M15PartA.node_welltyped p hw.1, _root_.Aux.M15PartA.node_welltyped q hw.2⟩

/- HOL4: !ctxt. wf_dep (dependency ctxt) -/
theorem wf_dep_dependency_ctxt :
    ∀ ctxt, wf_dep (dependency ctxt) := by
  intro ctxt p q h
  exact ⟨(dependency_props ctxt p q h).1, (dependency_props ctxt p q h).2.1⟩

/- HOL4: !p q dep. wf_dep dep /\ subst_clos dep p q ==>
  is_const_or_type p /\ is_const_or_type q /\
  (ISR p ==> welltyped $ OUTR p) /\ (ISR q ==> welltyped $ OUTR q) -/
theorem wf_dep_subst_clos :
    ∀ p q dep, wf_dep dep ∧ subst_clos dep p q → is_const_or_type p ∧ is_const_or_type q ∧ (ISR p →
        welltyped (OUTR p)) ∧ (ISR q → welltyped (OUTR q)) := by
  rintro p q dep ⟨hw, a, b, s, rfl, rfl, hd⟩
  have hp := LR_TYPE_SUBST_type_preserving a s (hw a b hd).1
  have hq := LR_TYPE_SUBST_type_preserving b s (hw a b hd).2
  exact ⟨hp, hq, _root_.Aux.M15PartA.node_welltyped _ hp, _root_.Aux.M15PartA.node_welltyped _ hq⟩

/- HOL4: !dep. wf_dep dep ==> wf_dep $ subst_clos dep -/
theorem wf_dep_subst_clos' :
    ∀ dep, wf_dep dep → wf_dep (subst_clos dep) := by
  rintro dep hd x y ⟨a, b, s, rfl, rfl, hab⟩
  exact ⟨LR_TYPE_SUBST_type_preserving a s (hd a b hab).1,
    LR_TYPE_SUBST_type_preserving b s (hd a b hab).2⟩

/- HOL4: !a b rho dep. wf_dep dep /\ subst_clos dep a b
  ==> subst_clos dep (LR_TYPE_SUBST rho a) (LR_TYPE_SUBST rho b) -/
theorem subst_clos_LR_TYPE_SUBST :
    ∀ a b rho dep, wf_dep dep ∧ subst_clos dep a b →
      subst_clos dep (LR_TYPE_SUBST rho a) (LR_TYPE_SUBST rho b) := by
  rintro a b rho dep ⟨hd, x, y, s, rfl, rfl, hxy⟩
  refine ⟨x, y, s.map (Prod.map (TYPE_SUBST rho) id) ++ rho, ?_, ?_, hxy⟩
  · exact LR_TYPE_SUBST_compose s rho x (hd x y hxy).1
  · exact LR_TYPE_SUBST_compose s rho y (hd x y hxy).2

/- HOL4: !rho dep a b. TC (subst_clos dep) a b /\ wf_dep dep
  ==> TC (subst_clos dep) (LR_TYPE_SUBST rho a) (LR_TYPE_SUBST rho b) -/
theorem TC_subst_clos_LR_TYPE_SUBST :
    ∀ rho dep a b, TC (subst_clos dep) a b ∧ wf_dep dep →
      TC (subst_clos dep) (LR_TYPE_SUBST rho a) (LR_TYPE_SUBST rho b) := by
  rintro rho dep a b ⟨h, hd⟩
  induction h with
  | base x y h => exact TC.base _ _ (subst_clos_LR_TYPE_SUBST x y rho dep ⟨hd, h⟩)
  | step x y z h h' ih ih' => exact TC.step _ _ _ ih ih'

/- HOL4: !dep. wf_dep (CURRY $ set dep) = wf_pqs dep -/
theorem wf_dep_wf_pqs :
    ∀ dep, wf_dep (CURRY (LIST_TO_SET dep)) ↔ wf_pqs dep := by
  intro dep
  rw [wf_pqs, _root_.Aux.M15PartA.every_mem]
  constructor
  · intro h p hp
    exact h p.1 p.2 hp
  · intro h x y hxy
    exact h (x,y) hxy

end holSyntaxCyclicity
namespace Aux.M15PartA
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar holSyntaxCyclicity

/-- An ascending sequence that returns to its first edge gives a cycle. -/
theorem ascending_repeat_cyclic (dep : Node → Node → Prop) (ps : llist (Node × Node))
    (hm : monotone dep) (hd : HOL.llist.every (UNCURRY dep) ps) (ha : seq_asc_inf ps)
    (m : Nat) (hm0 : 0 < m) (he : LNTH m ps = LNTH 0 ps) : cyclic_dep dep := by
  have hnf := ha.2.1
  have hlen : ∀ n, (THE (LTAKE n ps)).length = n := fun n => NOT_LFINITE_LENGTH ps n hnf
  obtain ⟨rs, hr, hp⟩ := seq_asc_mg_sol_path (THE (LTAKE (m+1) ps)) dep m
    ⟨every_LTAKE_EVERY' (m+1) _ ps ⟨hd, hnf⟩, hm, seq_asc_inf_seq_asc_LTAKE ps (m+1) ha, hm0,
      by change m < (THE (LTAKE (m+1) ps)).length; rw [hlen]; omega⟩
  rw [TAKE_LTAKE_EQ_LTAKE_LTAKE ps m (m+1) ⟨hnf, by omega⟩] at hr hp
  have hle := has_mg_sol_leq_imp _ _ rs dep
    ⟨ha.2.2 m hm0, hr, hm, every_LTAKE_EVERY' m _ ps ⟨hd, hnf⟩⟩
  have hrl : rs.length = m := hr.1.2.1.trans (hlen m)
  have hp0 : THE (LNTH m ps) = EL 0 (THE (LTAKE m ps)) := by
    rw [he, LNTH_EL_LTAKE ps 0 m ⟨Or.inl hnf, hm0⟩]; rfl
  rw [hp0, last_el rs (by intro h; simp [h] at hrl; omega),
    last_el (THE (LTAKE m ps)) (by intro h; have := hlen m; simp [h] at this; omega)] at hle
  exact ⟨THE (LTAKE m ps), rs, hp, hle⟩

theorem nonterminating_cyclic (dep : Node → Node → Prop) (hm : monotone dep) (hc : composable_dep dep)
    (hw : wf_dep dep) (hf : FINITE (UNCURRY dep)) (hn : ¬ terminating (TC (subst_clos dep))) :
    cyclic_dep dep := by
  obtain ⟨f, hchain⟩ := not_terminating_chain _ hn
  have hex : ∀ i, ∃ z : (Node × Node) × Subst,
      f i = LR_TYPE_SUBST z.2 z.1.1 ∧ f (i+1) = LR_TYPE_SUBST z.2 z.1.2 ∧ dep z.1.1 z.1.2 := by
    intro i
    obtain ⟨a, b, s, h1, h2, h3⟩ := hchain i
    exact ⟨((a, b), s), h1, h2, h3⟩
  let z := fun i => Classical.choose (hex i)
  have hz := fun i => Classical.choose_spec (hex i)
  let ps : llist (Node × Node) := LGENLIST (fun i => (z i).1) none
  let rs : llist Subst := LGENLIST (fun i => (z i).2) none
  have hpn : ∀ i, LNTH i ps = some (z i).1 := fun i => gen_nth _ i
  have hrn : ∀ i, LNTH i rs = some (z i).2 := fun i => gen_nth _ i
  have hnf : ¬ LFINITE ps := gen_infinite _
  have hd : HOL.llist.every (UNCURRY dep) ps := by
    intro i x hx
    have hxe : (z i).1 = x := Option.some.inj ((hpn i).symm.trans hx)
    subst x
    exact (hz i).2.2
  have hs : sol_seq_inf rs ps := by
    refine ⟨?_, gen_infinite _, hnf, ?_⟩
    · intro i
      rw [hpn, hrn, hpn, hrn]
      exact (hz i).2.1.symm.trans (hz (i+1)).1
    · intro i x hx
      have hxe : (z i).1 = x := Option.some.inj ((hpn i).symm.trans hx)
      subst x
      exact hw _ _ (hz i).2.2
  obtain ⟨K, hK⟩ := finite_repeats (UNCURRY dep) ps ⟨hnf, hf, hd⟩
  obtain ⟨k, hk, hasc⟩ := ascending_suffix_from rs ps dep hm hc hd hs (K+1)
  obtain ⟨n, hkn, he⟩ := hK k (by omega)
  refine ascending_repeat_cyclic dep (THE (LDROP k ps)) hm (every_THE_LDROP ps _ k ⟨hnf, hd⟩) hasc
    (n-k) (by omega) ?_
  rw [LNTH_THE_DROP _ k ps (Or.inl hnf), LNTH_THE_DROP _ k ps (Or.inl hnf),
    show n-k+k = n by omega, Nat.zero_add]
  exact he.symm

end Aux.M15PartA
namespace holSyntaxCyclicity
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar

/- HOL4: !dep. monotone dep
  /\ composable_dep dep
  /\ wf_dep dep
  /\ FINITE $ UNCURRY dep
  /\ ~ (terminating $ TC $ subst_clos dep)
  ==> cyclic_dep dep -/
theorem not_terminating_imp_cyclic :
    ∀ dep, monotone dep ∧ composable_dep dep ∧ wf_dep dep ∧ FINITE (UNCURRY dep) ∧
      ¬ terminating (TC (subst_clos dep)) → cyclic_dep dep := by
  rintro dep ⟨hm, hc, hw, hf, hn⟩
  exact _root_.Aux.M15PartA.nonterminating_cyclic dep hm hc hw hf hn

/- HOL4: !dep. monotone dep
  /\ wf_dep dep
  /\ FINITE $ UNCURRY dep
  /\ cyclic_dep dep
  ==> ~ (terminating $ TC $ subst_clos dep) -/
theorem cyclic_imp_not_terminating :
    ∀ dep, monotone dep ∧ wf_dep dep ∧ FINITE (UNCURRY dep) ∧ cyclic_dep dep →
      ¬ terminating (TC (subst_clos dep)) := by
  rintro dep ⟨_, hw, _, ps, rs, hp, hcycle⟩ hterm
  have hlen : rs.length = ps.length := hp.2.2.1
  have hn : 0 < rs.length := hp.2.1
  have hs : sol_seq rs ps := by simpa only [List.drop_zero] using hp.2.2.2.2.2
  have hd : EVERY (UNCURRY dep) ps := by simpa only [List.drop_zero] using hp.2.2.2.1
  have hedge (i : Nat) (hi : i < rs.length) :
      subst_clos dep (LR_TYPE_SUBST (EL i rs) (EL i ps).1) (LR_TYPE_SUBST (EL i rs) (EL i ps).2) := by
    refine ⟨(EL i ps).1, (EL i ps).2, EL i rs, rfl, rfl, ?_⟩
    exact (_root_.Aux.M15PartA.every_mem _ _).mp hd (EL i ps)
      (_root_.Aux.M15PartA.el_mem ps i (by omega))
  let a := LR_TYPE_SUBST (EL 0 rs) (EL 0 ps).1
  have hpath : ∀ j, j < rs.length → TC (subst_clos dep) a (LR_TYPE_SUBST (EL j rs) (EL j ps).2) := by
    intro j
    induction j with
    | zero => intro _; exact TC.base _ _ (hedge 0 hn)
    | succ j ih =>
      intro hj
      apply TC.step _ (LR_TYPE_SUBST (EL j rs) (EL j ps).2) _ (ih (by omega))
      have he := hs.2.2 j hj
      rw [he]
      exact TC.base _ _ (hedge (j+1) hj)
  have hp0 : is_const_or_type (EL 0 ps).1 :=
    (sol_seq_is_const_or_type rs ps 0 ⟨hs, by change 0 < ps.length; omega⟩).1
  have hwa : is_const_or_type a := LR_TYPE_SUBST_type_preserving _ _ hp0
  obtain ⟨e, _, he⟩ := (equiv_ts_on_FV [] (EL 0 rs) (EL 0 ps).1 hp0).mp hp.2.2.2.2.1
  rw [LR_TYPE_SUBST_NIL _ hp0] at he
  obtain ⟨_, _, s, hinstance⟩ := (is_instance_LR_eq _ _).mp hcycle
  let t := e.map (Prod.map (TYPE_SUBST s) id) ++ s
  have hend : LR_TYPE_SUBST t a =
      LR_TYPE_SUBST (EL (rs.length-1) rs) (EL (ps.length-1) ps).2 := by
    change LR_TYPE_SUBST (e.map (Prod.map (TYPE_SUBST s) id) ++ s) a = _
    rw [← LR_TYPE_SUBST_compose e s a hwa, ← he, hinstance]
  have hloop : TC (subst_clos dep) a (LR_TYPE_SUBST t a) := by
    rw [hend, ← hlen]
    exact hpath (rs.length-1) (by omega)
  let B : Node → Prop := fun x => ∃ u : Subst, x = LR_TYPE_SUBST u a
  obtain ⟨x, ⟨u, rfl⟩, hmin⟩ := hterm B ⟨a, [], (LR_TYPE_SUBST_NIL a hwa).symm⟩
  have hstep := TC_subst_clos_LR_TYPE_SUBST u dep a (LR_TYPE_SUBST t a) ⟨hloop, hw⟩
  apply hmin (LR_TYPE_SUBST u (LR_TYPE_SUBST t a)) hstep
  exact ⟨t.map (Prod.map (TYPE_SUBST u) id) ++ u, LR_TYPE_SUBST_compose t u a hwa⟩

/- HOL4: !dep. monotone dep
  /\ composable_dep dep
  /\ wf_dep dep
  /\ FINITE $ UNCURRY dep
  ==>
  (~ (terminating $ TC $ subst_clos dep) <=> cyclic_dep dep) -/
theorem cyclic_eq_not_terminating :
    ∀ dep, monotone dep ∧ composable_dep dep ∧ wf_dep dep ∧ FINITE (UNCURRY dep) →
      (¬ terminating (TC (subst_clos dep)) ↔ cyclic_dep dep) := by
  rintro dep ⟨hm, hc, hw, hf⟩
  exact ⟨fun hn => not_terminating_imp_cyclic dep ⟨hm, hc, hw, hf, hn⟩,
    fun hy => cyclic_imp_not_terminating dep ⟨hm, hw, hf, hy⟩⟩

/- HOL4: !dep. monotone (CURRY $ set dep) = monotone_compute dep -/
theorem monotone_compute_eq :
    ∀ dep, monotone (CURRY (LIST_TO_SET dep)) ↔ monotone_compute dep := by
  intro dep
  rw [monotone_compute, _root_.Aux.M15PartA.every_mem]
  constructor
  · intro h p hp
    exact h p.1 p.2 hp
  · intro h x y hxy
    exact h (x,y) hxy

/- HOL4: !ctxt. monotone (dependency ctxt) = monotone_compute (dependency_compute ctxt) -/
theorem monotone_dependency_eq :
    ∀ ctxt, monotone (dependency ctxt) ↔ monotone_compute (dependency_compute ctxt) := by
  intro ctxt
  rw [← DEPENDENCY_EQUIV]
  exact monotone_compute_eq _

/- HOL4: !ty ty':type. ty # ty' ==> ~is_instance ty ty' /\ ~is_instance ty' ty -/
theorem orth_ty_NOT_is_instance :
    ∀ ty ty', orth_ty ty ty' →
      ¬ (overloading_holSyntax.is_instance ty ty') ∧ ¬ (overloading_holSyntax.is_instance ty' ty) := by
  intro ty ty' h
  exact ⟨fun hi => h ⟨ty', hi, is_instance_refl ty'⟩,
    fun hi => h ⟨ty, is_instance_refl ty, hi⟩⟩

/- HOL4: (!x y s. unify_LR (INR x) y = SOME s ==> ?c ty ty'. x = Const c ty /\ y = INR $ Const c ty')
  /\ (!x y s. unify_LR (INL x) y = SOME s ==> ?ty. y = INL ty)
  /\ (!x y s. unify_LR y (INR x) = SOME s ==> ?c ty ty'. x = Const c ty /\ y = INR $ Const c ty')
  /\ (!x y s. unify_LR y (INL x) = SOME s ==> ?ty. y = INL ty) -/
theorem unify_LR_simps :
    (∀ x y s, unify_LR (Sum.inr x) y = some s → ∃ c ty ty', x = Const c ty ∧ y = Sum.inr (Const c ty')) ∧
      (∀ x y s, unify_LR (Sum.inl x) y = some s →
        ∃ ty, y = Sum.inl ty) ∧ (∀ x y s, unify_LR y (Sum.inr x) = some s →
      ∃ c ty ty', x = Const c ty ∧ y = Sum.inr (Const c ty')) ∧ ∀ x y s, unify_LR y (Sum.inl x) = some s →
    ∃ ty, y = Sum.inl ty := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y s h
    cases y with
    | inl t => cases x <;> simp [unify_LR] at h
    | inr y =>
      cases x <;> cases y <;> simp only [unify_LR] at h
      all_goals try contradiction
      rename_i c t d u
      split at h
      · subst d; exact ⟨c, t, u, rfl, rfl⟩
      · contradiction
  · intro x y s h
    cases y with
    | inl t => exact ⟨t, rfl⟩
    | inr y => cases y <;> simp [unify_LR] at h
  · intro x y s h
    cases y with
    | inl t => cases x <;> simp [unify_LR] at h
    | inr y =>
      cases x <;> cases y <;> simp only [unify_LR] at h
      all_goals try contradiction
      rename_i c t d u
      split at h
      · subst d; exact ⟨c, t, u, rfl, rfl⟩
      · contradiction
  · intro x y s h
    cases y with
    | inl t => exact ⟨t, rfl⟩
    | inr y => cases y <;> simp [unify_LR] at h

/- HOL4: !p q s1 s2. unify_LR p q = SOME (s1, s2)
  ==> LR_TYPE_SUBST s1 p = LR_TYPE_SUBST s2 q -/
theorem unify_LR_sound :
    ∀ p q s1 s2, unify_LR p q = some (s1, s2) → LR_TYPE_SUBST s1 p = LR_TYPE_SUBST s2 q := by
  intro p q s1 s2 h
  have hp : is_const_or_type p := by
    cases p with
    | inl => trivial
    | inr p => cases p <;> simp_all [unify_LR, is_const_or_type]
  have hq : is_const_or_type q := by
    cases q with
    | inl => trivial
    | inr q => cases q <;> cases p <;> simp_all [unify_LR, is_const_or_type]
  rcases _root_.Aux.M15PartA.node_cases p hp with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    rcases _root_.Aux.M15PartA.node_cases q hq with ⟨u, rfl⟩ | ⟨d, u, rfl⟩ <;>
    simp only [unify_LR] at h
  · exact congrArg Sum.inl (unify_sound t u s1 s2 h)
  · contradiction
  · contradiction
  · split at h
    · subst d
      simpa [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT]
        using congrArg (fun t => (Sum.inr (Const c t) : Node)) (unify_sound t u s1 s2 h)
    · contradiction

/- HOL4: !p q. IS_SOME (unify_LR p q) <=>
    case (p, q) of
      | (INL ty, INL ty') => ~(ty # ty')
      | (INR $ Const c ty, INR $ Const d ty') =>
          if c = d then ~(ty # ty') else F
      | _ => F -/
theorem unify_LR_complete' :
    ∀ p q, IS_SOME (unify_LR p q) ↔
      match p, q with
      | .inl ty, .inl ty' => ¬ orth_ty ty ty'
      | .inr (Const c ty), .inr (Const d ty') => if c = d then ¬ orth_ty ty ty' else False
      | _, _ => False := by
  intro p q
  cases p with
  | inl t =>
    cases q with
    | inl u => exact (unify_complete t u).symm
    | inr q => cases q <;> simp [unify_LR, IS_SOME]
  | inr p =>
    cases q with
    | inl u => cases p <;> simp [unify_LR, IS_SOME]
    | inr q =>
      cases p <;> cases q <;> simp only [unify_LR]
      all_goals first
        | exact Iff.rfl
        | (split <;> (try simp_all only [if_pos, if_neg]) <;>
            first | exact (unify_complete _ _).symm | exact Iff.rfl)

/- HOL4: !p q. is_const_or_type p /\ is_const_or_type q
  ==> (IS_SOME (unify_LR p q) <=> ~orth_LR p q) -/
theorem unify_LR_complete :
    ∀ p q, is_const_or_type p ∧ is_const_or_type q → (IS_SOME (unify_LR p q) ↔ ¬ (orth_LR p q)) := by
  rintro p q ⟨hp, hq⟩
  rw [unify_LR_complete']
  rcases _root_.Aux.M15PartA.node_cases p hp with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    rcases _root_.Aux.M15PartA.node_cases q hq with ⟨u, rfl⟩ | ⟨d, u, rfl⟩ <;>
    simp [orth_LR, orth_ci]

/- HOL4: !p q. is_const_or_type p /\ is_const_or_type q
  ==> (orth_LR p q <=> unify_LR p q = NONE) -/
theorem unify_LR_complete'' :
    ∀ p q, is_const_or_type p ∧ is_const_or_type q → (orth_LR p q ↔ unify_LR p q = none) := by
  intro p q h
  have hh := unify_LR_complete p q h
  cases he : unify_LR p q <;> simp_all [IS_SOME]

/- HOL4: !ty ty' r. unify_types [(ty,ty')] [] = SOME r
  ==> ?r'. unify_types [(ty',ty)] [] = SOME r'
  /\ equiv_ts_on r r' (tyvars ty)
  /\ equiv_ts_on r r' (tyvars ty') -/
theorem unify_types_symm :
    ∀ ty ty' r, unify_types [(ty, ty')] [] = some r →
      ∃ r', unify_types [(ty', ty)] [] = some r' ∧ equiv_ts_on r r' (tyvars ty) ∧
      equiv_ts_on r r' (tyvars ty') := by
  intro t u r hr
  have hs := unify_types_sound r t u hr
  have hex := (unify_types_complete u t).mp ⟨r,hs.symm⟩
  cases ht : unify_types [(u,t)] [] with
  | none => simp [ht,IS_SOME] at hex
  | some s =>
    have hs' := unify_types_sound s u t ht
    obtain ⟨_,_,_,_,_,_,_,_,_,_,pm,_⟩ := unify_types_IMP_invariant _ _ hr
    obtain ⟨_,_,_,_,_,_,_,_,_,_,qm,_⟩ := unify_types_IMP_invariant _ _ ht
    obtain ⟨e,he⟩ := pm s (by simp [EVERY,hs'])
    obtain ⟨f,hf⟩ := qm r (by simp [EVERY,hs])
    have he' := he.1
    have hf' := hf.1
    refine ⟨s,rfl,?_,?_⟩
    · exact equiv_ts_on_mg_sol e f () () r s t ⟨he'.2.1,hf'.2.2⟩
    · exact equiv_ts_on_mg_sol e f () () r s u ⟨he'.2.2,hf'.2.1⟩

/- HOL4: !ty ty' r s r' s'. unify ty ty' = SOME (r,s)
  /\ TYPE_SUBST r' ty = TYPE_SUBST s' ty'
  ==> ?rr ss. TYPE_SUBST rr (TYPE_SUBST r ty) = TYPE_SUBST r' ty
  /\ TYPE_SUBST ss (TYPE_SUBST s ty') = TYPE_SUBST s' ty' -/
theorem unify_mgu :
    ∀ ty ty' r s r' s', unify ty ty' = some (r, s) ∧ TYPE_SUBST r' ty = TYPE_SUBST s' ty' →
      ∃ rr ss, TYPE_SUBST rr (TYPE_SUBST r ty) = TYPE_SUBST r' ty ∧
      TYPE_SUBST ss (TYPE_SUBST s ty') = TYPE_SUBST s' ty' := by
  rintro t u a b a' b' ⟨hu,heq⟩
  let nt := normalise_tyvars_rec t (chr 'a')
  let nu := normalise_tyvars_rec u (chr 'b')
  obtain ⟨it,hit⟩ := (invertible_on_tyvars t nt.2).mp
    (invertible_on_normalise_tyvars_rec t (chr 'a'))
  obtain ⟨iu,hiu⟩ := (invertible_on_tyvars u nu.2).mp
    (invertible_on_normalise_tyvars_rec u (chr 'b'))
  let l := it.map (Prod.map (TYPE_SUBST a') id) ++ a'
  let r := iu.map (Prod.map (TYPE_SUBST b') id) ++ b'
  have hl : TYPE_SUBST l nt.1 = TYPE_SUBST a' t := by
    change TYPE_SUBST (it.map (Prod.map (TYPE_SUBST a') id) ++ a') (TYPE_SUBST nt.2 t) = _
    rw [← TYPE_SUBST_compose,hit]
  have hr : TYPE_SUBST r nu.1 = TYPE_SUBST b' u := by
    change TYPE_SUBST (iu.map (Prod.map (TYPE_SUBST b') id) ++ b') (TYPE_SUBST nu.2 u) = _
    rw [← TYPE_SUBST_compose,hiu]
  let pre := (tyvars nt.1).map (fun x => (TYPE_SUBST l (Tyvar x),Tyvar x))
  let c := pre ++ r
  have hd : ALL_DISTINCT (MAP Prod.snd pre) := by
    simpa [pre,MAP,List.map_map,Function.comp_def] using
      (ALL_DISTINCT_MAP_inj' (tyvars nt.1) Tyvar (by simp)).mp (tyvars_ALL_DISTINCT nt.1)
  have hc1 : TYPE_SUBST c nt.1 = TYPE_SUBST a' t := by
    apply Eq.trans ?_ hl
    apply (equal_ts_on_tyvars c l nt.1).mp
    intro x hx
    have hm : (TYPE_SUBST l (Tyvar x),Tyvar x) ∈ pre := List.mem_map.mpr ⟨x,hx,rfl⟩
    exact (TYPE_SUBST_drop_suffix pre x (List.mem_map.mpr ⟨_,hm,rfl⟩) r).trans
      (TYPE_SUBST_MEM' pre x _ ⟨hd,hm⟩)
  have hc2 : TYPE_SUBST c nu.1 = TYPE_SUBST b' u := by
    apply Eq.trans ?_ hr
    apply TYPE_SUBST_reduce_list2
    apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    intro x hx hm
    obtain ⟨p,hp,hpx⟩ := List.mem_map.mp hm
    obtain ⟨y,hy,hyp⟩ := List.mem_map.mp hp
    have hxy : y = x := type.Tyvar.inj ((congrArg Prod.snd hyp).trans hpx)
    subst y
    exact _root_.Aux.M14PartA.null_inter_iff.mp
      (normalise_tyvars_rec_chr_diff2 t u (chr 'a') (chr 'b') (by decide)) x hy hx
  unfold unify at hu
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at hu
  obtain ⟨z,hz,rfl,rfl⟩ := hu
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pm,_⟩ := unify_types_IMP_invariant _ _ hz
  obtain ⟨e,he⟩ := pm c (by change EVERY _ [(nt.1,nu.1)]; simp only [EVERY]; exact ⟨hc1.trans (heq.trans hc2.symm),trivial⟩)
  have hleft := he.1.2.1
  have hright := he.1.2.2
  refine ⟨e,e,?_,?_⟩
  · rw [← TYPE_SUBST_compose]
    exact hleft.trans hc1
  · rw [← TYPE_SUBST_compose]
    exact hright.trans hc2

/- HOL4: !p s s' r. unify (TYPE_SUBST s p) p = SOME (r,s')
  ==> equiv_ts_on [] r (tyvars (TYPE_SUBST s p)) /\ equiv_ts_on s s' (tyvars p) -/
theorem unify_TYPE_SUBST :
    ∀ p s s' r, unify (TYPE_SUBST s p) p = some (r, s') →
      equiv_ts_on [] r (tyvars (TYPE_SUBST s p)) ∧ equiv_ts_on s s' (tyvars p) := by
  intro p s s' r hu
  have hs := unify_sound (TYPE_SUBST s p) p r s' hu
  obtain ⟨e,f,he,hf⟩ := unify_mgu (TYPE_SUBST s p) p r s' [] s
    ⟨hu,by rw [TYPE_SUBST_NIL]⟩
  constructor
  · exact equiv_ts_on_mg_sol r e () () [] r (TYPE_SUBST s p)
      ⟨by rw [TYPE_SUBST_NIL],he⟩
  · exact equiv_ts_on_mg_sol r f () () s s' p ⟨hs,hf⟩

/- HOL4: !ty ty' s s'. unify ty ty' = SOME (s,s')
  ==> ?r r'. unify ty' ty = SOME (r',r)
  /\ equiv_ts_on s r (tyvars ty)
  /\ equiv_ts_on s' r' (tyvars ty') -/
theorem unify_symm :
    ∀ ty ty' s s', unify ty ty' = some (s, s') →
      ∃ r r', unify ty' ty = some (r', r) ∧ equiv_ts_on s r (tyvars ty) ∧ equiv_ts_on s' r' (tyvars ty') := by
  intro t u a b hu
  have hs := unify_sound t u a b hu
  have hno : ¬ orth_ty u t := by
    intro h
    exact h ⟨TYPE_SUBST a t,⟨b,hs⟩,⟨a,rfl⟩⟩
  have hex := (unify_complete u t).mp hno
  cases hv : unify u t with
  | none => simp [hv,IS_SOME] at hex
  | some v =>
    obtain ⟨c,d⟩ := v
    have hs' := unify_sound u t c d hv
    obtain ⟨e,f,he,hf⟩ := unify_mgu t u a b d c ⟨hu,hs'.symm⟩
    obtain ⟨e',f',he',hf'⟩ := unify_mgu u t c d b a ⟨hv,hs.symm⟩
    exact ⟨d,c,rfl,equiv_ts_on_mg_sol e f' () () a d t ⟨he,hf'⟩,
      equiv_ts_on_mg_sol f e' () () b c u ⟨hf,he'⟩⟩

/- HOL4: !p s s' r. unify p (TYPE_SUBST s p) = SOME (s',r)
  ==> equiv_ts_on [] r (tyvars (TYPE_SUBST s p)) /\ equiv_ts_on s s' (tyvars p) -/
theorem unify_TYPE_SUBST' :
    ∀ p s s' r, unify p (TYPE_SUBST s p) = some (s', r) →
      equiv_ts_on [] r (tyvars (TYPE_SUBST s p)) ∧ equiv_ts_on s s' (tyvars p) := by
  intro p s s' r hu
  obtain ⟨a, b, hb, ha, hr⟩ := unify_symm p (TYPE_SUBST s p) s' r hu
  have hh := unify_TYPE_SUBST p s a b hb
  exact ⟨equiv_ts_on_trans _ _ _ _ ⟨hh.1, (equiv_ts_on_symm _ _ _).mp hr⟩,
    equiv_ts_on_trans _ _ _ _ ⟨hh.2, (equiv_ts_on_symm _ _ _).mp ha⟩⟩

/- HOL4: !q p r_q r_p η. var_renaming η
  /\ unify (TYPE_SUBST η q) p = SOME (r_q,r_p)
  ==> ?s_q s_p r. unify q p = SOME (s_q,s_p)
    /\ equiv_ts_on s_q (MAP (TYPE_SUBST r_q ## I) η ++ r_q) (tyvars q)
    /\ equiv_ts_on s_p r_p (tyvars p) -/
theorem unify_TYPE_SUBST_var_renaming {α : Type} [Nonempty α] :
    ∀ q p r_q r_p η, var_renaming η ∧ unify (TYPE_SUBST η q) p = some (r_q, r_p) →
      ∃ s_q s_p, ∃ r : α, unify q p = some (s_q, s_p) ∧
      equiv_ts_on s_q (MAP (PAIR_MAP (TYPE_SUBST r_q) I) η ++ r_q) (tyvars q) ∧ equiv_ts_on s_p r_p (tyvars p) := by
  rintro q p a b e ⟨he,hu⟩
  let c := e.map (Prod.map (TYPE_SUBST a) id) ++ a
  have hc : TYPE_SUBST c q = TYPE_SUBST b p := by
    rw [← TYPE_SUBST_compose]
    exact unify_sound _ _ _ _ hu
  have hex := (unify_complete q p).mp
    (fun ho => ho ⟨TYPE_SUBST c q,⟨c,rfl⟩,⟨b,hc⟩⟩)
  cases hv : unify q p with
  | none => simp [hv,IS_SOME] at hex
  | some v =>
    obtain ⟨u,v⟩ := v
    have hs := unify_sound q p u v hv
    let d := (MAP SWAP e).map (Prod.map (TYPE_SUBST u) id) ++ u
    have hd : TYPE_SUBST d (TYPE_SUBST e q) = TYPE_SUBST u q := by
      rw [← TYPE_SUBST_compose,var_renaming_SWAP_id e q he]
    obtain ⟨s,t,hs',ht'⟩ := unify_mgu q p u v c b ⟨hv,hc⟩
    obtain ⟨s',t',hs'',ht''⟩ := unify_mgu (TYPE_SUBST e q) p a b d v ⟨hu,hd.trans hs⟩
    have hback : TYPE_SUBST s' (TYPE_SUBST c q) = TYPE_SUBST u q := by
      rw [← TYPE_SUBST_compose]
      exact hs''.trans hd
    exact ⟨u,v,Classical.choice inferInstance,rfl,
      equiv_ts_on_mg_sol s s' () () u c q ⟨hs',hback⟩,
      equiv_ts_on_mg_sol t t' () () v b p ⟨ht',ht''⟩⟩

/- HOL4: !q p r_q r_p η. var_renaming η
  /\ unify q p = SOME (r_q,r_p)
  ==> ?s_q s_p r. unify (TYPE_SUBST η q) p = SOME (s_q,s_p)
    /\ equiv_ts_on (MAP (TYPE_SUBST s_q ## I) η ++ s_q) r_q  (tyvars q)
    /\ equiv_ts_on s_p r_p (tyvars p) -/
theorem unify_TYPE_SUBST_var_renaming' {α : Type} [Nonempty α] :
    ∀ q p r_q r_p η, var_renaming η ∧ unify q p = some (r_q, r_p) →
      ∃ s_q s_p, ∃ r : α, unify (TYPE_SUBST η q) p = some (s_q, s_p) ∧
      equiv_ts_on (MAP (PAIR_MAP (TYPE_SUBST s_q) I) η ++ s_q) r_q (tyvars q) ∧ equiv_ts_on s_p r_p (tyvars p) := by
  rintro q p a b e ⟨he,hu⟩
  let d := (MAP SWAP e).map (Prod.map (TYPE_SUBST a) id) ++ a
  have hd : TYPE_SUBST d (TYPE_SUBST e q) = TYPE_SUBST a q := by
    rw [← TYPE_SUBST_compose,var_renaming_SWAP_id e q he]
  have hc := hd.trans (unify_sound q p a b hu)
  have hex := (unify_complete (TYPE_SUBST e q) p).mp
    (fun ho => ho ⟨TYPE_SUBST b p,⟨d,hc.symm⟩,⟨b,rfl⟩⟩)
  cases hv : unify (TYPE_SUBST e q) p with
  | none => simp [hv,IS_SOME] at hex
  | some v =>
    obtain ⟨u,v⟩ := v
    obtain ⟨a',b',_,hab,ha,hb⟩ := unify_TYPE_SUBST_var_renaming (α := α) q p u v e ⟨he,hv⟩
    have hab' : (a,b) = (a',b') := Option.some.inj (hu.symm.trans hab)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hab'
    exact ⟨u,v,Classical.choice inferInstance,rfl,
      (equiv_ts_on_symm _ _ _).mp ha,(equiv_ts_on_symm _ _ _).mp hb⟩

/- HOL4: !ty ty' r s r' s'. unify_LR ty ty' = SOME (r,s) /\ wf_pqs [(ty,ty')]
  /\ LR_TYPE_SUBST r' ty = LR_TYPE_SUBST s' ty'
  ==> ?rr ss. LR_TYPE_SUBST rr (LR_TYPE_SUBST r ty) = LR_TYPE_SUBST r' ty
  /\ LR_TYPE_SUBST ss (LR_TYPE_SUBST s ty') = LR_TYPE_SUBST s' ty' -/
theorem unify_LR_mgu :
    ∀ ty ty' r s r' s', unify_LR ty ty' = some (r, s) ∧ wf_pqs [(ty, ty')] ∧
      LR_TYPE_SUBST r' ty = LR_TYPE_SUBST s' ty' →
      ∃ rr ss, LR_TYPE_SUBST rr (LR_TYPE_SUBST r ty) = LR_TYPE_SUBST r' ty ∧
      LR_TYPE_SUBST ss (LR_TYPE_SUBST s ty') = LR_TYPE_SUBST s' ty' := by
  rintro p q r s r' s' ⟨h, hw, he⟩
  rcases _root_.Aux.M15PartA.node_cases p hw.1.1 with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    rcases _root_.Aux.M15PartA.node_cases q hw.1.2 with ⟨u, rfl⟩ | ⟨d, u, rfl⟩ <;>
    simp only [unify_LR] at h
  · obtain ⟨rr, ss, hr, hs⟩ := unify_mgu t u r s r' s' ⟨h, Sum.inl.inj he⟩
    exact ⟨rr, ss, congrArg Sum.inl hr, congrArg Sum.inl hs⟩
  · contradiction
  · contradiction
  · split at h
    · subst d
      have he' : TYPE_SUBST r' t = TYPE_SUBST s' u := by
        simpa [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT] using he
      obtain ⟨rr, ss, hr, hs⟩ := unify_mgu t u r s r' s' ⟨h, he'⟩
      refine ⟨rr, ss, ?_, ?_⟩ <;>
        simp [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, hr, hs]
    · contradiction

/- HOL4: !p s s' r. is_const_or_type p
  /\ unify_LR (LR_TYPE_SUBST s p) p = SOME (r,s')
  ==> equiv_ts_on [] r (FV (LR_TYPE_SUBST s p)) /\ equiv_ts_on s s' (FV p) -/
theorem unify_LR_LR_TYPE_SUBST :
    ∀ p s s' r, is_const_or_type p ∧ unify_LR (LR_TYPE_SUBST s p) p = some (r, s') →
      equiv_ts_on [] r (FV (LR_TYPE_SUBST s p)) ∧ equiv_ts_on s s' (FV p) := by
  rintro p s s' r ⟨hp, h⟩
  rcases _root_.Aux.M15PartA.node_cases p hp with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    simp only [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, unify_LR, if_pos rfl] at h
  all_goals simpa [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, FV, tvars]
    using unify_TYPE_SUBST t s s' r h

/- HOL4: !p s s' r. is_const_or_type p
  /\ unify_LR p (LR_TYPE_SUBST s p) = SOME (s',r)
  ==> equiv_ts_on [] r (FV (LR_TYPE_SUBST s p)) /\ equiv_ts_on s s' (FV p) -/
theorem unify_LR_LR_TYPE_SUBST' :
    ∀ p s s' r, is_const_or_type p ∧ unify_LR p (LR_TYPE_SUBST s p) = some (s', r) →
      equiv_ts_on [] r (FV (LR_TYPE_SUBST s p)) ∧ equiv_ts_on s s' (FV p) := by
  rintro p s s' r ⟨hp, h⟩
  rcases _root_.Aux.M15PartA.node_cases p hp with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    simp only [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, unify_LR, if_pos rfl] at h
  all_goals simpa [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, FV, tvars]
    using unify_TYPE_SUBST' t s s' r h

/- HOL4: !p p' s s'. unify_LR p p' = SOME (s,s') /\ wf_pqs [(p,p')]
  ==> ?r r'. unify_LR p' p = SOME (r',r)
  /\ equiv_ts_on s r (FV p)
  /\ equiv_ts_on s' r' (FV p') -/
theorem unify_LR_symm :
    ∀ p p' s s', unify_LR p p' = some (s, s') ∧ wf_pqs [(p, p')] →
      ∃ r r', unify_LR p' p = some (r', r) ∧ equiv_ts_on s r (FV p) ∧ equiv_ts_on s' r' (FV p') := by
  rintro p q s s' ⟨h, hw⟩
  rcases _root_.Aux.M15PartA.node_cases p hw.1.1 with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    rcases _root_.Aux.M15PartA.node_cases q hw.1.2 with ⟨u, rfl⟩ | ⟨d, u, rfl⟩ <;>
    simp only [unify_LR] at h
  · exact unify_symm t u s s' h
  · contradiction
  · contradiction
  · split at h
    · subst d
      simpa [unify_LR, FV, tvars] using unify_symm t u s s' h
    · contradiction

/- HOL4: !q p r_q r_p η. wf_pqs [(q,p)] /\ var_renaming η
  /\ unify_LR (LR_TYPE_SUBST η q) p = SOME (r_q,r_p)
  ==> ?s_q s_p r. unify_LR q p = SOME (s_q,s_p)
    /\ equiv_ts_on s_q (MAP (TYPE_SUBST r_q ## I) η ++ r_q) (FV q)
    /\ equiv_ts_on s_p r_p (FV p) -/
theorem unify_LR_LR_TYPE_SUBST_var_renaming1 {α : Type} [Nonempty α] :
    ∀ q p r_q r_p η, wf_pqs [(q, p)] ∧ var_renaming η ∧ unify_LR (LR_TYPE_SUBST η q) p = some (r_q, r_p) →
      ∃ s_q s_p, ∃ r : α, unify_LR q p = some (s_q, s_p) ∧
      equiv_ts_on s_q (MAP (PAIR_MAP (TYPE_SUBST r_q) I) η ++ r_q) (FV q) ∧ equiv_ts_on s_p r_p (FV p) := by
  rintro q p a b e ⟨hw, he, hu⟩
  rcases _root_.Aux.M15PartA.node_cases q hw.1.1 with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    rcases _root_.Aux.M15PartA.node_cases p hw.1.2 with ⟨u, rfl⟩ | ⟨d, u, rfl⟩ <;>
    simp only [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, unify_LR] at hu
  · exact unify_TYPE_SUBST_var_renaming t u a b e ⟨he, hu⟩
  · contradiction
  · contradiction
  · split at hu
    · subst d
      simpa [unify_LR, FV, tvars] using
        (unify_TYPE_SUBST_var_renaming (α := α) t u a b e ⟨he, hu⟩)
    · contradiction

/- HOL4: !q p r_q r_p η. wf_pqs [(q,p)] /\ var_renaming η
  /\ unify_LR q p = SOME (r_q,r_p)
  ==> ?s_q s_p r. unify_LR (LR_TYPE_SUBST η q) p = SOME (s_q,s_p)
    /\ equiv_ts_on (MAP (TYPE_SUBST s_q ## I) η ++ s_q) r_q (FV q)
    /\ equiv_ts_on s_p r_p (FV p) -/
theorem unify_LR_LR_TYPE_SUBST_var_renaming1' {α : Type} [Nonempty α] :
    ∀ q p r_q r_p η, wf_pqs [(q, p)] ∧ var_renaming η ∧ unify_LR q p = some (r_q, r_p) →
      ∃ s_q s_p, ∃ r : α, unify_LR (LR_TYPE_SUBST η q) p = some (s_q, s_p) ∧
      equiv_ts_on (MAP (PAIR_MAP (TYPE_SUBST s_q) I) η ++ s_q) r_q (FV q) ∧ equiv_ts_on s_p r_p (FV p) := by
  rintro q p a b e ⟨hw, he, hu⟩
  rcases _root_.Aux.M15PartA.node_cases q hw.1.1 with ⟨t, rfl⟩ | ⟨c, t, rfl⟩ <;>
    rcases _root_.Aux.M15PartA.node_cases p hw.1.2 with ⟨u, rfl⟩ | ⟨d, u, rfl⟩ <;>
    simp only [unify_LR] at hu
  · simpa only [LR_TYPE_SUBST, SUM_MAP, unify_LR] using
      (unify_TYPE_SUBST_var_renaming' (α := α) t u a b e ⟨he, hu⟩)
  · contradiction
  · contradiction
  · split at hu
    · subst d
      simpa [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, holSyntaxLib.RESULT, unify_LR, FV, tvars] using
        (unify_TYPE_SUBST_var_renaming' (α := α) t u a b e ⟨he, hu⟩)
    · contradiction

/- HOL4: !q p r_q r_p η. wf_pqs [(q,p)] /\ var_renaming η
  /\ unify_LR q (LR_TYPE_SUBST η p) = SOME (r_q,r_p)
  ==> ?s_q s_p r. unify_LR q p = SOME (s_q,s_p)
    /\ equiv_ts_on s_p (MAP (TYPE_SUBST r_p ## I) η ++ r_p) (FV p)
    /\ equiv_ts_on s_q r_q (FV q) -/
theorem unify_LR_LR_TYPE_SUBST_var_renaming2 {α : Type} [Nonempty α] :
    ∀ q p r_q r_p η, wf_pqs [(q, p)] ∧ var_renaming η ∧ unify_LR q (LR_TYPE_SUBST η p) = some (r_q, r_p) →
      ∃ s_q s_p, ∃ r : α, unify_LR q p = some (s_q, s_p) ∧
      equiv_ts_on s_p (MAP (PAIR_MAP (TYPE_SUBST r_p) I) η ++ r_p) (FV p) ∧ equiv_ts_on s_q r_q (FV q) := by
  rintro q p a b e ⟨hw,he,hu⟩
  have hq := hw.1.1
  have hp := hw.1.2
  have hep := LR_TYPE_SUBST_type_preserving p e hp
  obtain ⟨u,v,hs,ha,hb⟩ := unify_LR_symm q (LR_TYPE_SUBST e p) a b ⟨hu,⟨⟨hq,hep⟩,trivial⟩⟩
  obtain ⟨sp,sq,_,hs',hsp,hsq⟩ :=
    unify_LR_LR_TYPE_SUBST_var_renaming1 (α := α) p q v u e ⟨⟨⟨hp,hq⟩,trivial⟩,he,hs⟩
  obtain ⟨rp,rq,hout,hp',hq'⟩ := unify_LR_symm p q sp sq ⟨hs',⟨⟨hp,hq⟩,trivial⟩⟩
  have hcomp := (equiv_ts_on_FV_LR_TYPE_SUBST v b e p hp).mp ((equiv_ts_on_symm _ _ _).mp hb)
  refine ⟨rq,rp,Classical.choice inferInstance,hout,?_,?_⟩
  · exact equiv_ts_on_trans _ _ _ _ ⟨(equiv_ts_on_symm _ _ _).mp hp',
      equiv_ts_on_trans _ _ _ _ ⟨hsp,hcomp⟩⟩
  · exact equiv_ts_on_trans _ _ _ _ ⟨(equiv_ts_on_symm _ _ _).mp hq',
      equiv_ts_on_trans _ _ _ _ ⟨hsq,(equiv_ts_on_symm _ _ _).mp ha⟩⟩

/- HOL4: !q p r_q r_p η. wf_pqs [(q,p)] /\ var_renaming η
  /\ unify_LR q p = SOME (r_q,r_p)
  ==> ?s_q s_p r. unify_LR q (LR_TYPE_SUBST η p) = SOME (s_q,s_p)
    /\ equiv_ts_on (MAP (TYPE_SUBST s_p ## I) η ++ s_p) r_p (FV p)
    /\ equiv_ts_on s_q r_q (FV q) -/
theorem unify_LR_LR_TYPE_SUBST_var_renaming2' {α : Type} [Nonempty α] :
    ∀ q p r_q r_p η, wf_pqs [(q, p)] ∧ var_renaming η ∧ unify_LR q p = some (r_q, r_p) →
      ∃ s_q s_p, ∃ r : α, unify_LR q (LR_TYPE_SUBST η p) = some (s_q, s_p) ∧
      equiv_ts_on (MAP (PAIR_MAP (TYPE_SUBST s_p) I) η ++ s_p) r_p (FV p) ∧ equiv_ts_on s_q r_q (FV q) := by
  rintro q p a b e ⟨hw,he,hu⟩
  have hq := hw.1.1
  have hp := hw.1.2
  have hep := LR_TYPE_SUBST_type_preserving p e hp
  obtain ⟨u,v,hs,ha,hb⟩ := unify_LR_symm q p a b ⟨hu,hw⟩
  obtain ⟨sp,sq,_,hs',hsp,hsq⟩ :=
    unify_LR_LR_TYPE_SUBST_var_renaming1' (α := α) p q v u e ⟨⟨⟨hp,hq⟩,trivial⟩,he,hs⟩
  obtain ⟨rp,rq,hout,hp',hq'⟩ := unify_LR_symm (LR_TYPE_SUBST e p) q sp sq
    ⟨hs',⟨⟨hep,hq⟩,trivial⟩⟩
  have hcomp := (equiv_ts_on_FV_LR_TYPE_SUBST rp sp e p hp).mp ((equiv_ts_on_symm _ _ _).mp hp')
  refine ⟨rq,rp,Classical.choice inferInstance,hout,?_,?_⟩
  · exact equiv_ts_on_trans _ _ _ _ ⟨hcomp,
      equiv_ts_on_trans _ _ _ _ ⟨hsp,(equiv_ts_on_symm _ _ _).mp hb⟩⟩
  · exact equiv_ts_on_trans _ _ _ _ ⟨(equiv_ts_on_symm _ _ _).mp hq',
      equiv_ts_on_trans _ _ _ _ ⟨hsq,(equiv_ts_on_symm _ _ _).mp ha⟩⟩

/- HOL4: !q p s_q s_p. unify_LR q p = SOME (s_q,s_p)
  /\ invertible_on s_q (FV q)
  /\ is_const_or_type q /\ is_const_or_type p
  ==> is_instance_LR p q -/
theorem unify_LR_invertible_on_is_instance_LR1 :
    ∀ q p s_q s_p, unify_LR q p = some (s_q, s_p) ∧ invertible_on s_q (FV q) ∧ is_const_or_type q ∧
      is_const_or_type p → is_instance_LR p q := by
  rintro q p a b ⟨hu, hi, hq, hp⟩
  obtain ⟨r, hr⟩ := (invertible_on_FV q a hq).mp hi
  refine (is_instance_LR_eq q p).mpr ⟨hq, hp, b.map (Prod.map (TYPE_SUBST r) id) ++ r, ?_⟩
  rw [← LR_TYPE_SUBST_compose b r p hp, ← unify_LR_sound q p a b hu, hr]

/- HOL4: !q p s_q s_p. unify_LR q p = SOME (s_q,s_p)
  /\ invertible_on s_p (FV p)
  /\ is_const_or_type q /\ is_const_or_type p
  ==> is_instance_LR q p -/
theorem unify_LR_invertible_on_is_instance_LR2 :
    ∀ q p s_q s_p, unify_LR q p = some (s_q, s_p) ∧ invertible_on s_p (FV p) ∧ is_const_or_type q ∧
      is_const_or_type p → is_instance_LR q p := by
  rintro q p a b ⟨hu, hi, hq, hp⟩
  obtain ⟨r, hr⟩ := (invertible_on_FV p b hp).mp hi
  refine (is_instance_LR_eq p q).mpr ⟨hp, hq, a.map (Prod.map (TYPE_SUBST r) id) ++ r, ?_⟩
  rw [← LR_TYPE_SUBST_compose a r q hq, unify_LR_sound q p a b hu, hr]

/- HOL4: !q p s_q s_p. unify_LR q p = SOME (s_q,s_p)
  /\ invertible_on s_q (FV q)
  /\ is_const_or_type p /\ is_const_or_type q
  ==> ?s. var_renaming s /\ q = LR_TYPE_SUBST s (LR_TYPE_SUBST s_p p) -/
theorem unify_LR_invertible_on :
    ∀ q p s_q s_p, unify_LR q p = some (s_q, s_p) ∧ invertible_on s_q (FV q) ∧ is_const_or_type p ∧
      is_const_or_type q → ∃ s, var_renaming s ∧ q = LR_TYPE_SUBST s (LR_TYPE_SUBST s_p p) := by
  rintro q p a b ⟨hu, hi, hp, hq⟩
  have he := (equiv_ts_on_symm a [] (FV q)).mp ((invertible_on_equiv_ts_on_FV a q hq).mp hi)
  obtain ⟨r, hr, hh⟩ := (equiv_ts_on_FV [] a q hq).mp he
  refine ⟨r, hr, ?_⟩
  rwa [LR_TYPE_SUBST_NIL q hq, unify_LR_sound q p a b hu] at hh

/- HOL4: !q p s_q s_p. unify_LR q p = SOME (s_q,s_p)
  /\ invertible_on s_p (FV p)
  /\ is_const_or_type p /\ is_const_or_type q
  ==> ?s. var_renaming s /\ p = LR_TYPE_SUBST s (LR_TYPE_SUBST s_q q) -/
theorem unify_LR_invertible_on' :
    ∀ q p s_q s_p, unify_LR q p = some (s_q, s_p) ∧ invertible_on s_p (FV p) ∧ is_const_or_type p ∧
      is_const_or_type q → ∃ s, var_renaming s ∧ p = LR_TYPE_SUBST s (LR_TYPE_SUBST s_q q) := by
  rintro q p a b ⟨hu, hi, hp, hq⟩
  have he := (equiv_ts_on_symm b [] (FV p)).mp ((invertible_on_equiv_ts_on_FV b p hp).mp hi)
  obtain ⟨r, hr, hh⟩ := (equiv_ts_on_FV [] b p hp).mp he
  refine ⟨r, hr, ?_⟩
  rwa [LR_TYPE_SUBST_NIL p hp, ← unify_LR_sound q p a b hu] at hh

/- HOL4: has_path_to dep k x y =
    ?rs pqs. path_starting_at dep 0 rs pqs /\ k = LENGTH pqs
      /\ x = FST $ HD pqs
      /\ equiv y (LR_TYPE_SUBST (LAST rs) (SND $ LAST pqs)) -/
theorem has_path_to_eq (dep : Node → Node → Prop) (k : Nat) (x y : Node) :
    has_path_to dep k x y ↔ ∃ rs pqs, path_starting_at dep 0 rs pqs ∧ k = LENGTH pqs ∧ x = Prod.fst (HD pqs) ∧
      equiv y (LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs))) := by
  constructor
  · rintro ⟨rs,ps,hp,hl,he,hx,hy⟩
    exact ⟨rs,ps,hp,hl,hx,hy⟩
  · rintro ⟨rs,ps,hp,hl,hx,hy⟩
    obtain ⟨ts,e,ht,he,hfirst,heq⟩ := path_starting_at_norm dep rs ps hp
    have hlen := (path_starting_at_LENGTH dep 0 rs ps hp).1
    change 0 < ps.length at hlen
    have hrslen := hp.2.2.1
    have htslen := ht.2.2.1
    have hps : ps ≠ [] := by
      intro hempty
      have hz : ps.length = 0 := by rw [hempty]; rfl
      omega
    have hrs : rs ≠ [] := by
      intro hempty
      have hz : rs.length = 0 := by rw [hempty]; rfl
      omega
    have hts : ts ≠ [] := by
      intro hempty
      have hz : ts.length = 0 := by rw [hempty]; rfl
      omega
    have hro : EL (ps.length-1) rs = LAST rs := by
      rw [← hrslen]
      exact (_root_.Aux.M15PartA.last_el rs hrs).symm
    have hto : EL (ps.length-1) ts = LAST ts := by
      rw [← htslen]
      exact (_root_.Aux.M15PartA.last_el ts hts).symm
    have hpo : EL (ps.length-1) ps = LAST ps := (_root_.Aux.M15PartA.last_el ps hps).symm
    have hlast := (heq (ps.length-1) (by change ps.length-1 < ps.length; omega)).2
    simp only [hro,hto,hpo] at hlast
    have hwp := (_root_.Aux.M15PartA.every_mem _ _).mp hp.1 _ (_root_.Aux.M15PartA.last_mem ps hps)
    have hnode := (equal_ts_on_FV _ _ (LAST ps).2 hwp.2).mp hlast
    have hnode' := hnode.trans (LR_TYPE_SUBST_compose (LAST ts) e (LAST ps).2 hwp.2).symm
    have hwo := LR_TYPE_SUBST_type_preserving (LAST ps).2 (LAST rs) hwp.2
    have hwn := LR_TYPE_SUBST_type_preserving (LAST ps).2 (LAST ts) hwp.2
    exact ⟨ts,ps,ht,hl,hfirst,hx,equiv_trans _ _ _
      ⟨equiv_is_const_or_type _ _ ⟨hwo,hy⟩,hwo,hwn,hy,e,he,hnode'⟩⟩

/- HOL4: !dep x y. ~has_path_to dep 0 x y -/
theorem has_path_to_simps :
    ∀ dep x y, ¬ has_path_to dep 0 x y := by
  rintro dep x y ⟨rs, ps, hp, hl, _⟩
  have h := (path_starting_at_LENGTH dep 0 rs ps hp).1
  change 0 < ps.length at h
  change 0 = ps.length at hl
  omega

/- HOL4: !dep n x y. has_path_to dep n x y ==> 0 < n -/
theorem has_path_to_LENGTH :
    ∀ dep n x y, has_path_to dep n x y → 0 < n := by
  rintro dep n x y ⟨rs, ps, hp, hl, _⟩
  have h := (path_starting_at_LENGTH dep 0 rs ps hp).1
  simpa only [hl] using h

/- HOL4: !s dep k x y. var_renaming s /\ is_const_or_type x /\ is_const_or_type y ==>
    has_path_to dep k x (LR_TYPE_SUBST s y) = has_path_to dep k x y -/
theorem has_path_to_var_renaming :
    ∀ s dep k x y, var_renaming s ∧ is_const_or_type x ∧ is_const_or_type y →
      (has_path_to dep k x (LR_TYPE_SUBST s y) ↔ has_path_to dep k x y) := by
  rintro s dep k x y ⟨hs, hx, hy⟩
  have he rs ps (hp : path_starting_at dep 0 rs ps) :
      equiv (LR_TYPE_SUBST s y) (LR_TYPE_SUBST (LAST rs) (LAST ps).2) ↔
        equiv y (LR_TYPE_SUBST (LAST rs) (LAST ps).2) := by
    have hne : ps ≠ [] := by
      intro h
      have hlen := (path_starting_at_LENGTH dep 0 rs ps hp).1
      simp [h] at hlen
    have hw := (_root_.Aux.M15PartA.every_mem _ _).mp hp.1 _ (_root_.Aux.M15PartA.last_mem ps hne)
    exact equiv_LR_TYPE_SUBST1 s y _ ⟨hy, LR_TYPE_SUBST_type_preserving _ _ hw.2, hs⟩
  constructor
  · rintro ⟨rs, ps, hp, hl, ht, hx, h⟩
    exact ⟨rs, ps, hp, hl, ht, hx, (he rs ps hp).mp h⟩
  · rintro ⟨rs, ps, hp, hl, ht, hx, h⟩
    exact ⟨rs, ps, hp, hl, ht, hx, (he rs ps hp).mpr h⟩

/- HOL4: !dep n x y. has_path_to dep n x y ==> is_const_or_type x /\ is_const_or_type y -/
theorem has_path_to_is_const_or_type :
    ∀ dep n x y, has_path_to dep n x y → is_const_or_type x ∧ is_const_or_type y := by
  rintro dep n x y ⟨rs, ps, hp, hl, he, rfl, hy⟩
  have hlen := path_starting_at_LENGTH dep 0 rs ps hp
  have hw : ∀ z ∈ ps, is_const_or_type z.1 ∧ is_const_or_type z.2 :=
    (_root_.Aux.M15PartA.every_mem _ _).mp hp.1
  have hfirst := hw _ (_root_.Aux.M15PartA.el_mem ps 0 hlen.1)
  have hlast : is_const_or_type (LAST ps).2 := by
    rw [(path_starting_at_LAST dep 0 rs ps hp).1]
    exact (hw _ (_root_.Aux.M15PartA.el_mem ps _ (by unfold PRE; change ps.length - 1 < ps.length; have hh : 0 < ps.length := hlen.1; omega))).2
  exact ⟨hfirst.1, equiv_is_const_or_type _ _ ⟨LR_TYPE_SUBST_type_preserving _ _ hlast, hy⟩⟩

/- HOL4: !x y z dep k. is_const_or_type z
  /\ has_path_to dep k x y /\ equiv y z
  ==> has_path_to dep k x z -/
theorem has_path_to_equiv :
    ∀ x y z dep k, is_const_or_type z ∧ has_path_to dep k x y ∧ equiv y z → has_path_to dep k x z := by
  rintro x y z dep k ⟨hz, hp, hyz⟩
  have hy := (has_path_to_is_const_or_type dep k x y hp).2
  obtain ⟨rs, ps, hpath, hl, he, hx, hyt⟩ := hp
  refine ⟨rs, ps, hpath, hl, he, hx, ?_⟩
  have hne : ps ≠ [] := by
    intro hh
    have hn := (path_starting_at_LENGTH dep 0 rs ps hpath).1
    simp [hh] at hn
  have hw := (_root_.Aux.M15PartA.every_mem _ _).mp hpath.1 _ (_root_.Aux.M15PartA.last_mem ps hne)
  have ht := LR_TYPE_SUBST_type_preserving (LAST ps).2 (LAST rs) hw.2
  exact equiv_trans z y _ ⟨hz, hy, ht, equiv_symm_imp y z ⟨hz, hyz⟩, hyt⟩

/- HOL4: !dep x z. monotone dep
  ==> has_path_to dep 1 x z
    = ?y. dep x y /\ equiv y z /\ is_const_or_type x /\ is_const_or_type y /\ is_const_or_type z -/
theorem has_path_to_ONE :
    ∀ dep x z, monotone dep →
      (has_path_to dep 1 x z ↔ ∃ y, dep x y ∧ equiv y z ∧ is_const_or_type x ∧ is_const_or_type y ∧
        is_const_or_type z) := by
  intro dep x z hm
  constructor
  · rintro ⟨rs, ps, hp, hl, he, hx, hz⟩
    obtain ⟨pq, hps⟩ := _root_.Aux.M15PartA.singleton_of_length_one ps hl.symm
    subst ps
    obtain ⟨r, hrs⟩ := _root_.Aux.M15PartA.singleton_of_length_one rs hp.2.2.1
    subst rs
    have hw : is_const_or_type pq.1 ∧ is_const_or_type pq.2 := hp.1.1
    have hd : dep pq.1 pq.2 := hp.2.2.2.1.1
    have hf : equal_ts_on [] r (FV pq.2) := equal_ts_on_subset [] r (FV pq.1) (FV pq.2)
      ⟨he, fun a ha => (_root_.Aux.M15PartA.every_mem _ _).mp (hm pq.1 pq.2 hd) a ha⟩
    have hq := (equal_ts_on_FV [] r pq.2 hw.2).mp hf
    rw [LR_TYPE_SUBST_NIL pq.2 hw.2] at hq
    change equiv z (LR_TYPE_SUBST r pq.2) at hz
    rw [← hq] at hz
    have hz' := equiv_is_const_or_type pq.2 z ⟨hw.2, hz⟩
    change x = pq.1 at hx
    subst x
    exact ⟨pq.2, hd, equiv_symm_imp z pq.2 ⟨hw.2, hz⟩, hw.1, hw.2, hz'⟩
  · rintro ⟨y, hd, hyz, hx, hy, hz⟩
    refine ⟨[[]], [(x,y)], ?_, rfl, equal_ts_on_refl _ _, rfl, ?_⟩
    · refine ⟨by exact ⟨⟨hx, hy⟩, True.intro⟩, by decide, rfl, ?_, equiv_ts_on_refl _ _, ?_⟩
      · exact ⟨hd, True.intro⟩
      · exact ⟨⟨⟨hx, hy⟩, True.intro⟩, rfl, fun i hi => by simp at hi⟩
    · change equiv z (LR_TYPE_SUBST [] y)
      rw [LR_TYPE_SUBST_NIL y hy]
      exact equiv_symm_imp y z ⟨hz, hyz⟩


/- HOL4: !k dep x y. wf_dep dep /\ 0 < k ==>
  has_path_to dep (SUC k) x y
  = (?s z' y'. dep z' y' /\ equiv y (LR_TYPE_SUBST s y') /\ is_const_or_type y
    /\ has_path_to dep k x (LR_TYPE_SUBST s z')) -/
theorem has_path_to_ind_eq :
    ∀ k dep x y, wf_dep dep ∧ 0 < k →
      (has_path_to dep (Nat.succ k) x y ↔ ∃ s z' y', dep z' y' ∧ equiv y (LR_TYPE_SUBST s y') ∧
        is_const_or_type y ∧ has_path_to dep k x (LR_TYPE_SUBST s z')) := by
  rintro k dep x y ⟨hw, hk⟩
  constructor
  · intro h
    obtain ⟨rs, ps, hp, hl, hx, hy⟩ := (has_path_to_eq _ _ _ _).mp h
    have hpl : ps.length = k+1 := hl.symm
    have hrl : rs.length = k+1 := hp.2.2.1.trans hpl
    have hpt := path_starting_at_shorten 0 k rs ps dep ⟨hk, by change k ≤ ps.length; omega, hp⟩
    have htlp : (TAKE k ps).length = k := by simp [TAKE,hpl]
    have htlr : (TAKE k rs).length = k := by simp [TAKE,hrl]
    have hnep : TAKE k ps ≠ [] := by intro he; simp [he] at htlp; omega
    have hner : TAKE k rs ≠ [] := by intro he; simp [he] at htlr; omega
    have hb : LR_TYPE_SUBST (LAST (TAKE k rs)) (LAST (TAKE k ps)).2 =
        LR_TYPE_SUBST (EL k rs) (EL k ps).1 := by
      rw [_root_.Aux.M15PartA.last_el _ hner, _root_.Aux.M15PartA.last_el _ hnep]
      simp only [LENGTH, htlp, htlr, PRE,
        _root_.Aux.M15PartA.el_take rs (k-1) k (by omega),
        _root_.Aux.M15PartA.el_take ps (k-1) k (by omega)]
      have hs : sol_seq rs ps := by simpa only [List.drop_zero] using hp.2.2.2.2.2
      have he := hs.2.2 (k-1) (by omega)
      simpa only [show k-1+1 = k by omega] using he
    have hdep := (_root_.Aux.M15PartA.every_mem _ _).mp hp.2.2.2.1 (EL k ps)
      (by simpa only [List.drop_zero] using _root_.Aux.M15PartA.el_mem ps k (by omega))
    have hlastp : LAST ps = EL k ps := by
      simpa only [LENGTH, PRE, hpl, Nat.add_sub_cancel] using (path_starting_at_LAST dep 0 rs ps hp).1
    have hlastr : LAST rs = EL k rs := by
      simpa only [LENGTH, PRE, hrl, Nat.add_sub_cancel] using (path_starting_at_LAST dep 0 rs ps hp).2
    refine ⟨EL k rs, (EL k ps).1, (EL k ps).2, hdep,
      by simpa only [hlastp, hlastr] using hy, (has_path_to_is_const_or_type _ _ _ _ h).2, ?_⟩
    apply (has_path_to_eq _ _ _ _).mpr
    refine ⟨TAKE k rs, TAKE k ps, hpt, htlp.symm, ?_, ?_⟩
    · change x = (EL 0 (TAKE k ps)).1
      rw [_root_.Aux.M15PartA.el_take ps 0 k hk]
      exact hx
    · rw [hb]
      exact equiv_refl _ (LR_TYPE_SUBST_type_preserving _ _ (hw _ _ hdep).1)
  · rintro ⟨s, z, t, hd, hy, hyw, hpre⟩
    obtain ⟨rs, ps, hp, hl, hx, e, he, hlast⟩ := (has_path_to_eq _ _ _ _).mp hpre
    have hwt := hw z t hd
    have hst := LR_TYPE_SUBST_type_preserving t s hwt.2
    have hps : ps ≠ [] := by intro he; simp [he] at hl; omega
    let f := MAP SWAP e
    have hf : var_renaming f := var_renaming_SWAP_IMP e he
    have hwp := (_root_.Aux.M15PartA.every_mem _ _).mp hp.1 _
      (_root_.Aux.M15PartA.last_mem ps hps)
    have hwend := LR_TYPE_SUBST_type_preserving (LAST ps).2 (LAST rs) hwp.2
    have hlast' : LR_TYPE_SUBST (LAST rs) (LAST ps).2 = LR_TYPE_SUBST f (LR_TYPE_SUBST s z) := by
      have hh := congrArg (LR_TYPE_SUBST f) hlast
      rw [var_renaming_SWAP_LR_id e _ ⟨he,hwend⟩] at hh
      exact hh.symm
    let r := MAP (PAIR_MAP (TYPE_SUBST f) I) s ++ f
    have hb : LR_TYPE_SUBST (LAST rs) (LAST ps).2 = LR_TYPE_SUBST r z :=
      hlast'.trans (LR_TYPE_SUBST_compose s f z hwt.1)
    have hpnew := _root_.Aux.M15PartA.path_append dep rs ps r (z,t) hp hwt hd hb
    apply (has_path_to_eq _ _ _ _).mpr
    refine ⟨rs ++ [r], ps ++ [(z,t)], hpnew, by simpa [hl], ?_, ?_⟩
    · have hh : HD (ps ++ [(z,t)]) = HD ps := by
        cases ps with
        | nil => exact (hps rfl).elim
        | cons => rfl
      simpa only [hh] using hx
    · rw [(FRONT_LAST_APPEND rs r).2, (FRONT_LAST_APPEND ps (z,t)).2]
      have hrt := LR_TYPE_SUBST_type_preserving t r hwt.2
      apply equiv_trans y (LR_TYPE_SUBST s t) (LR_TYPE_SUBST r t)
      refine ⟨hyw,hst,hrt,hy,?_⟩
      apply equiv_symm_imp _ _ ⟨hst, f, hf, ?_⟩
      exact (LR_TYPE_SUBST_compose s f t hwt.2).symm

/- HOL4: !k dep x y. wf_dep dep /\ has_path_to dep (SUC $ SUC k) x y
  ==> ?y. has_path_to dep (SUC k) x y -/
theorem has_path_to_shorten :
    ∀ k dep x y, wf_dep dep ∧ has_path_to dep (Nat.succ (Nat.succ k)) x y →
      ∃ y, has_path_to dep (Nat.succ k) x y := by
  rintro k dep x y ⟨hd, hp⟩
  obtain ⟨s, z, y', _, _, _, h⟩ := (has_path_to_ind_eq (k+1) dep x y ⟨hd, by omega⟩).mp hp
  exact ⟨_, h⟩

/- HOL4: !k k' dep x y. wf_dep dep /\ has_path_to dep (SUC $ SUC k) x y /\ k' <= k
  ==> ?y. has_path_to dep (SUC k') x y -/
theorem has_path_to_shorten' :
    ∀ k k' dep x y, wf_dep dep ∧ has_path_to dep (Nat.succ (Nat.succ k)) x y ∧ k' ≤ k →
      ∃ y, has_path_to dep (Nat.succ k') x y := by
  intro k
  induction k with
  | zero =>
    rintro k' dep x y ⟨hd, hp, hk⟩
    have : k' = 0 := by omega
    subst k'
    exact has_path_to_shorten 0 dep x y ⟨hd, hp⟩
  | succ k ih =>
    rintro k' dep x y ⟨hd, hp, hk⟩
    obtain ⟨z, hz⟩ := has_path_to_shorten (k+1) dep x y ⟨hd, hp⟩
    by_cases he : k' = k+1
    · subst k'; exact ⟨z, hz⟩
    · exact ih k' dep x z ⟨hd, hz, by omega⟩

/- HOL4: !dep. wf_dep dep ==> cyclic_dep dep =
    ?n x y. has_path_to dep n x y /\ is_instance_LR x y -/
theorem cyclic_dep_eq :
    ∀ dep, wf_dep dep → (cyclic_dep dep ↔ ∃ n x y, has_path_to dep n x y ∧ is_instance_LR x y) := by
  intro dep hw
  constructor
  · rintro ⟨ps, rs, hp, hi⟩
    have hr : rs ≠ [] := by
      intro he
      have hn := hp.2.1
      simp [he] at hn
    have hps : ps ≠ [] := by
      intro he
      have hn := (path_starting_at_LENGTH dep 0 rs ps hp).1
      simp [he] at hn
    have hwlast := (_root_.Aux.M15PartA.every_mem _ _).mp hp.1 _ (_root_.Aux.M15PartA.last_mem ps hps)
    have hlast := LR_TYPE_SUBST_type_preserving (LAST ps).2 (LAST rs) hwlast.2
    refine ⟨ps.length, (HD ps).1, LR_TYPE_SUBST (LAST rs) (LAST ps).2, ?_, ?_⟩
    · exact (has_path_to_eq dep _ _ _).mpr ⟨rs, ps, hp, rfl, rfl, equiv_refl _ hlast⟩
    · simpa only [_root_.Aux.M15PartA.last_el rs hr, _root_.Aux.M15PartA.last_el ps hps] using hi
  · rintro ⟨n, x, y, ⟨rs, ps, hp, hl, he, rfl, η, hη, hy⟩, hi⟩
    have hps : ps ≠ [] := by
      intro he
      have hn := (path_starting_at_LENGTH dep 0 rs ps hp).1
      simp [he] at hn
    have hr : rs ≠ [] := by intro he; have hn := hp.2.1; simp [he] at hn
    have hwfirst := (_root_.Aux.M15PartA.every_mem _ _).mp hp.1 _ (_root_.Aux.M15PartA.el_mem ps 0
      (path_starting_at_LENGTH dep 0 rs ps hp).1)
    have hwlast := (_root_.Aux.M15PartA.every_mem _ _).mp hp.1 _ (_root_.Aux.M15PartA.last_mem ps hps)
    have hwsub := LR_TYPE_SUBST_type_preserving (LAST ps).2 (LAST rs) hwlast.2
    rw [hy] at hi
    have hin := (is_instance_LR_var_renaming2 (HD ps).1 _ η ⟨hη, hwfirst.1, hwsub⟩).mp hi
    refine ⟨ps, rs, hp, ?_⟩
    simpa only [_root_.Aux.M15PartA.last_el rs hr, _root_.Aux.M15PartA.last_el ps hps] using hin

/- HOL4: ~cyclic_len dep 0 -/
theorem cyclic_len_simps (dep : Node → Node → Prop) :
    ¬ cyclic_len dep 0 := by
  rintro ⟨x, y, hp, _⟩
  exact has_path_to_simps dep x y hp

/- HOL4: !dep. wf_pqs dep /\ monotone (CURRY $ set dep) ==>
    ~cyclic_len (CURRY $ set dep) 1
    = EVERY ($~ o UNCURRY is_instance_LR) dep -/
theorem cyclic_len_ONE :
    ∀ dep, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) → (¬ cyclic_len (CURRY (LIST_TO_SET dep)) 1 ↔
        EVERY (Not ∘ UNCURRY is_instance_LR) dep) := by
  rintro dep ⟨hw, hm⟩
  constructor
  · intro hn
    apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    intro pq hpq hi
    have hwpq := (_root_.Aux.M15PartA.every_mem _ _).mp hw pq hpq
    exact hn ⟨pq.1, pq.2, (has_path_to_ONE _ _ _ hm).mpr
      ⟨pq.2, hpq, equiv_refl _ hwpq.2, hwpq.1, hwpq.2, hwpq.2⟩, hi⟩
  · intro he
    rintro ⟨x, y, hp, hi⟩
    obtain ⟨z, hz, ⟨s, hs, hzy⟩, hx, hwz, hwy⟩ := (has_path_to_ONE _ _ _ hm).mp hp
    have hin : is_instance_LR x z := by
      rw [hzy]
      exact (is_instance_LR_var_renaming2 x y s ⟨hs, hx, hwy⟩).mpr hi
    exact (_root_.Aux.M15PartA.every_mem _ _).mp he (x,z) hz hin

/- HOL4: !dep. wf_dep dep ==> cyclic_dep dep = (?k. cyclic_len dep k) -/
theorem cyclic_until :
    ∀ dep, wf_dep dep → (cyclic_dep dep ↔ ∃ k, cyclic_len dep k) := by
  intro dep hd
  exact cyclic_dep_eq dep hd

/- HOL4: !dep. wf_dep dep /\ monotone dep /\ cyclic_len dep 1 ==> cyclic_len dep 2 -/
theorem NOT_cyclic_len_TWO_ONE :
    ∀ dep, wf_dep dep ∧ monotone dep ∧ cyclic_len dep 1 → cyclic_len dep 2 := by
  rintro dep ⟨hw,hm,x,z,hpath,hinst⟩
  obtain ⟨y,hdep,⟨e,he,hyz⟩,hx,hy,hz⟩ := (has_path_to_ONE dep x z hm).mp hpath
  have hxy : is_instance_LR x y := by
    rw [hyz]
    exact (is_instance_LR_var_renaming2 x z e ⟨he,hx,hz⟩).mpr hinst
  obtain ⟨_,_,s,hs⟩ := (is_instance_LR_eq y x).mp hxy
  have hys := LR_TYPE_SUBST_type_preserving y s hy
  refine ⟨x,LR_TYPE_SUBST s y,?_,?_⟩
  · apply (has_path_to_ind_eq 1 dep x (LR_TYPE_SUBST s y) ⟨hw,by decide⟩).mpr
    refine ⟨s,x,y,hdep,equiv_refl _ hys,hys,?_⟩
    rw [hs]
    exact (has_path_to_ONE dep x y hm).mpr ⟨y,hdep,equiv_refl _ hy,hx,hy,hy⟩
  · apply (is_instance_LR_eq _ _).mpr
    refine ⟨hys,hx,s.map (Prod.map (TYPE_SUBST s) id) ++ s,?_⟩
    exact (LR_TYPE_SUBST_compose s s x hx).symm.trans (congrArg (LR_TYPE_SUBST s) hs)

/- HOL4: !p q. wf_pqs [(p,q)]
  ==> composable p q = (is_instance_LR p q \/ is_instance_LR q p \/ orth_LR p q) -/
theorem composable_eq :
    ∀ p q, wf_pqs [(p, q)] → (composable p q ↔ is_instance_LR p q ∨ is_instance_LR q p ∨ orth_LR p q) := by
  intro p q hw
  have hpq : is_const_or_type p ∧ is_const_or_type q := by simpa [wf_pqs, EVERY] using hw
  constructor
  · intro hc
    cases hu : unify_LR p q with
    | none => exact Or.inr (Or.inr ((unify_LR_complete'' p q hpq).mpr hu))
    | some v =>
      rcases v with ⟨a,b⟩
      rcases hc a b hu with hi | hi
      · exact Or.inr (Or.inl (unify_LR_invertible_on_is_instance_LR1 p q a b ⟨hu, hi, hpq⟩))
      · exact Or.inl (unify_LR_invertible_on_is_instance_LR2 p q a b ⟨hu, hi, hpq⟩)
  · intro h a b hu
    rcases h with hi | hi | ho
    · obtain ⟨_, _, r, hr⟩ := (is_instance_LR_eq q p).mp hi
      obtain ⟨rr, ss, _, hs⟩ := unify_LR_mgu p q a b r []
        ⟨hu, hw, by simpa [LR_TYPE_SUBST_NIL q hpq.2] using hr⟩
      exact Or.inr ((invertible_on_FV q b hpq.2).mpr ⟨ss, by simpa [LR_TYPE_SUBST_NIL q hpq.2] using hs⟩)
    · obtain ⟨_, _, r, hr⟩ := (is_instance_LR_eq p q).mp hi
      obtain ⟨rr, ss, hs, _⟩ := unify_LR_mgu p q a b [] r
        ⟨hu, hw, by simpa [LR_TYPE_SUBST_NIL p hpq.1] using hr.symm⟩
      exact Or.inl ((invertible_on_FV p a hpq.1).mpr ⟨rr, by simpa [LR_TYPE_SUBST_NIL p hpq.1] using hs⟩)
    · have he := (unify_LR_complete'' p q hpq).mp ho
      rw [hu] at he
      cases he

/- HOL4: !s q p. is_const_or_type q /\ is_const_or_type p /\ var_renaming s
  ==> composable (LR_TYPE_SUBST s q) p = composable q p -/
theorem composable_var_renaming1 :
    ∀ s q p, is_const_or_type q ∧ is_const_or_type p ∧ var_renaming s →
      (composable (LR_TYPE_SUBST s q) p ↔ composable q p) := by
  rintro s q p ⟨hq, hp, hs⟩
  rw [composable_eq _ _ (by simp [wf_pqs, EVERY, hp, LR_TYPE_SUBST_type_preserving q s hq]),
    composable_eq _ _ (by simp [wf_pqs, EVERY, hq, hp]),
    is_instance_LR_var_renaming1 q p s ⟨hs, hq, hp⟩,
    is_instance_LR_var_renaming2 p q s ⟨hs, hp, hq⟩,
    orth_LR_var_renaming1 q p s ⟨hs, hq, hp⟩]

/- HOL4: !s q p. is_const_or_type q /\ is_const_or_type p /\ var_renaming s
  ==> composable q (LR_TYPE_SUBST s p) = composable q p -/
theorem composable_var_renaming2 :
    ∀ s q p, is_const_or_type q ∧ is_const_or_type p ∧ var_renaming s →
      (composable q (LR_TYPE_SUBST s p) ↔ composable q p) := by
  rintro s q p ⟨hq, hp, hs⟩
  rw [composable_eq _ _ (by simp [wf_pqs, EVERY, hq, LR_TYPE_SUBST_type_preserving p s hp]),
    composable_eq _ _ (by simp [wf_pqs, EVERY, hq, hp]),
    is_instance_LR_var_renaming2 q p s ⟨hs, hq, hp⟩,
    is_instance_LR_var_renaming1 p q s ⟨hs, hp, hq⟩,
    orth_LR_var_renaming2 q p s ⟨hs, hq, hp⟩]

/- HOL4: !s q p. is_const_or_type q /\ is_const_or_type p /\ var_renaming s
  ==> composable (LR_TYPE_SUBST s q) (LR_TYPE_SUBST s p) = composable q p -/
theorem composable_var_renaming12 :
    ∀ s q p, is_const_or_type q ∧ is_const_or_type p ∧ var_renaming s →
      (composable (LR_TYPE_SUBST s q) (LR_TYPE_SUBST s p) ↔ composable q p) := by
  rintro s q p ⟨hq, hp, hs⟩
  exact (composable_var_renaming1 s q (LR_TYPE_SUBST s p)
    ⟨hq, LR_TYPE_SUBST_type_preserving p s hp, hs⟩).trans
    (composable_var_renaming2 s q p ⟨hq, hp, hs⟩)

/- HOL4: !dep. wf_dep dep ==> composable_dep dep =
  !pqs rs p q. dep p q /\ path_starting_at dep 0 rs pqs
  ==> composable (LR_TYPE_SUBST (LAST rs) (SND (LAST pqs))) p -/
theorem composable_dep_eq :
    ∀ dep, wf_dep dep → (composable_dep dep ↔ ∀ pqs rs p q, dep p q ∧ path_starting_at dep 0 rs pqs →
        composable (LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs))) p) := by
  intro dep hw
  have he ps rs p q (hd : dep p q) (hp : path_starting_at dep 0 rs ps) :
      composable (LR_TYPE_SUBST (LAST rs) (LAST ps).2) p ↔
        is_instance_LR p (LR_TYPE_SUBST (LAST rs) (LAST ps).2) ∨
        is_instance_LR (LR_TYPE_SUBST (LAST rs) (LAST ps).2) p ∨
        orth_LR (LR_TYPE_SUBST (LAST rs) (LAST ps).2) p := by
    have hn : ps ≠ [] := by
      intro he
      have h := (path_starting_at_LENGTH dep 0 rs ps hp).1
      simp [he] at h
    have hq := (_root_.Aux.M15PartA.every_mem _ _).mp hp.1 _ (_root_.Aux.M15PartA.last_mem ps hn)
    have hwp : is_const_or_type p := (hw p q hd).1
    exact (composable_eq _ _ (by
      simp only [wf_pqs, EVERY]
      exact ⟨⟨LR_TYPE_SUBST_type_preserving _ _ hq.2, hwp⟩, trivial⟩)).trans
        (by simp only [or_assoc, or_comm, or_left_comm])
  constructor
  · intro hc ps rs p q ⟨hd, hp⟩
    exact (he ps rs p q hd hp).mpr (hc ps rs p q ⟨hd, hp⟩)
  · intro hc ps rs p q ⟨hd, hp⟩
    exact (he ps rs p q hd hp).mp (hc ps rs p q ⟨hd, hp⟩)

/- HOL4: !dep. wf_dep dep ==> composable_dep dep =
  !n x y p q. dep p q /\ has_path_to dep n x y
  ==> composable y p -/
theorem composable_dep_eq' :
    ∀ dep, wf_dep dep → (composable_dep dep ↔ ∀ n x y p q, dep p q ∧ has_path_to dep n x y → composable y p) := by
  intro dep hw
  rw [composable_dep_eq dep hw]
  constructor
  · rintro hc n x y p q ⟨hd, rs, ps, hp, hl, he, hx, η, hη, hy⟩
    have hps : ps ≠ [] := by
      intro he
      have hn := (path_starting_at_LENGTH dep 0 rs ps hp).1
      simp [he] at hn
    have hwlast := (_root_.Aux.M15PartA.every_mem _ _).mp hp.1 _ (_root_.Aux.M15PartA.last_mem ps hps)
    have hwsub := LR_TYPE_SUBST_type_preserving (LAST ps).2 (LAST rs) hwlast.2
    rw [hy]
    exact (composable_var_renaming1 η _ p ⟨hwsub, (hw p q hd).1, hη⟩).mpr (hc ps rs p q ⟨hd, hp⟩)
  · rintro hc ps rs p q ⟨hd, hp⟩
    have hps : ps ≠ [] := by
      intro he
      have hn := (path_starting_at_LENGTH dep 0 rs ps hp).1
      simp [he] at hn
    have hwlast := (_root_.Aux.M15PartA.every_mem _ _).mp hp.1 _ (_root_.Aux.M15PartA.last_mem ps hps)
    have hwsub := LR_TYPE_SUBST_type_preserving (LAST ps).2 (LAST rs) hwlast.2
    apply hc ps.length (HD ps).1 _ p q ⟨hd, ?_⟩
    exact (has_path_to_eq dep _ _ _).mpr ⟨rs, ps, hp, rfl, rfl, equiv_refl _ hwsub⟩

/- HOL4: !p q. wf_pqs [(p,q)]
  ==> (composable_one q p = Ignore
    <=> orth_LR q p \/ ?s_q s_p. unify_LR q p = SOME (s_q, s_p) /\
              invertible_on s_p (FV p) /\ ~invertible_on s_q (FV q)) -/
theorem composable_one_ignore :
    ∀ p q, wf_pqs [(p, q)] →
      (composable_one q p = Ignore ↔ orth_LR q p ∨ ∃ s_q s_p, unify_LR q p = some (s_q, s_p) ∧
        invertible_on s_p (FV p) ∧ ¬ invertible_on s_q (FV q)) := by
  intro p q hw
  have hpq : is_const_or_type q ∧ is_const_or_type p := by
    simpa [wf_pqs, EVERY, and_comm] using hw
  rw [unify_LR_complete'' q p hpq]
  cases hu : unify_LR q p with
  | none => simp [composable_one, hu]
  | some v =>
    rcases v with ⟨a,b⟩
    by_cases ha : invertible_on a (FV q) <;> by_cases hb : invertible_on b (FV p) <;>
      simp [composable_one, hu, ha, hb] <;> grind

/- HOL4: !p q. wf_pqs [(p,q)]
  ==> (composable_one q p = Ignore
    <=> (composable q p /\ ~(is_instance_LR p q))) -/
theorem composable_one_ignore' :
    ∀ p q, wf_pqs [(p, q)] → (composable_one q p = Ignore ↔ composable q p ∧ ¬ (is_instance_LR p q)) := by
  intro p q hw
  have hp := hw.1.1
  have hq := hw.1.2
  have hinv : ∀ a b, unify_LR q p = some (a,b) →
      (invertible_on a (FV q) ↔ is_instance_LR p q) := by
    intro a b hu
    constructor
    · exact fun hi => unify_LR_invertible_on_is_instance_LR1 q p a b ⟨hu, hi, hq, hp⟩
    · intro hi
      obtain ⟨_, _, s, he⟩ := (is_instance_LR_eq q p).mp hi
      have hu' := hu
      rw [← he] at hu'
      have hh := (unify_LR_LR_TYPE_SUBST p s b a ⟨hp, hu'⟩).1
      rw [he] at hh
      exact (invertible_on_equiv_ts_on_FV a q hq).mpr ((equiv_ts_on_symm [] a (FV q)).mp hh)
  cases hu : unify_LR q p with
  | none =>
    have horth := (unify_LR_complete'' q p ⟨hq,hp⟩).mpr hu
    have hnot : ¬ is_instance_LR p q := by
      intro hi
      exact ((orth_LR_is_instance_LR_equiv q p ⟨hq,hp⟩).mpr
        ⟨q, hq, is_instance_LR_refl q hq, hi⟩) horth
    simp [composable_one, hu, composable, hnot]
  | some ab =>
    rcases ab with ⟨a,b⟩
    rw [← hinv a b hu]
    by_cases ha : invertible_on a (FV q) <;> by_cases hb : invertible_on b (FV p) <;>
      simp [composable_one, composable, hu, ha, hb]

/- HOL4: !p q s. wf_pqs [(p,q)]
  ==> (composable_one q p = Continue s
    <=> ?s_q s_p. unify_LR q p = SOME (s_q, s_p) /\ (
        s = s_p /\ ~invertible_on s_p (FV p) /\ invertible_on s_q (FV q)
        \/ (s = [] /\ invertible_on s_p (FV p) /\ invertible_on s_q (FV q)))) -/
theorem composable_one_continue :
    ∀ p q s, wf_pqs [(p, q)] →
      (composable_one q p = Continue s ↔
        ∃ s_q s_p, unify_LR q p = some (s_q, s_p) ∧ (s = s_p ∧ ¬ invertible_on s_p (FV p) ∧
        invertible_on s_q (FV q) ∨ s = [] ∧ invertible_on s_p (FV p) ∧ invertible_on s_q (FV q))) := by
  intro p q s _
  cases hu : unify_LR q p with
  | none => simp [composable_one, hu]
  | some v =>
    rcases v with ⟨a,b⟩
    by_cases ha : invertible_on a (FV q) <;> by_cases hb : invertible_on b (FV p) <;>
      simp [composable_one, hu, ha, hb] <;> grind

/- HOL4: !p q. wf_pqs [(p,q)]
  ==> (composable_one q p = Uncomposable <=> ~composable q p) -/
theorem composable_one_uncomposable :
    ∀ p q, wf_pqs [(p, q)] → (composable_one q p = Uncomposable ↔ ¬ composable q p) := by
  intro p q _
  cases hu : unify_LR q p with
  | none => simp [composable_one, composable, hu]
  | some v =>
    rcases v with ⟨a,b⟩
    by_cases ha : invertible_on a (FV q) <;> by_cases hb : invertible_on b (FV p) <;>
      simp [composable_one, composable, hu, ha, hb]

/- HOL4: !q dep. is_const_or_type q /\ wf_pqs dep
  ==> composable_step_inv q dep dep [] -/
theorem composable_step_init :
    ∀ q dep, is_const_or_type q ∧ wf_pqs dep → composable_step_inv q dep dep [] := by
  rintro q dep ⟨hq, hw⟩
  refine ⟨hq, hw, [], by simp, ?_, by trivial⟩
  simp

/- HOL4: !dep' dep res q steps.
  composable_step_inv q dep dep' steps
  /\ composable_step q dep' steps = INL res
  ==> composable_step_inv q dep [] res -/
theorem composable_step_imp_INL :
    ∀ dep' dep res q steps, composable_step_inv q dep dep' steps ∧
      composable_step q dep' steps = Sum.inl res → composable_step_inv q dep [] res := by
  rintro rest dep res q steps ⟨⟨hq,hw,init,hdep,hinit,hcomp⟩,hrun⟩
  let Q := fun (p : Node × Node) x => ∃ a b, unify_LR q p.1 = some (a,b) ∧
    invertible_on a (FV q) ∧ (¬ invertible_on b (FV p.1) → x = LR_TYPE_SUBST b p.2) ∧
    (invertible_on b (FV p.1) → x = p.2)
  have run : ∀ rest steps res, wf_pqs rest → composable_step q rest steps = Sum.inl res →
      (∀ x, x ∈ res ↔ x ∈ steps ∨ ∃ p ∈ rest, Q p x) ∧
        EVERY (fun p => composable q p.1) rest := by
    intro rest
    induction rest with
    | nil =>
      intro steps res _ hr
      have he : steps = res := Sum.inl.inj hr
      subst res
      exact ⟨by simp,trivial⟩
    | cons p rest ih =>
      intro steps res hwr hr
      have hp := hwr.1
      have hwt := hwr.2
      cases hu : unify_LR q p.1 with
      | none =>
        have hr' : composable_step q rest steps = Sum.inl res := by
          simpa only [composable_step,composable_one,hu] using hr
        obtain ⟨hm,hc⟩ := ih steps res hwt hr'
        refine ⟨?_,⟨?_,hc⟩⟩
        · intro x
          simpa [Q,hu] using hm x
        · intro a b hab
          rw [hu] at hab
          contradiction
      | some ab =>
        obtain ⟨a,b⟩ := ab
        by_cases ha : invertible_on a (FV q) <;>
          by_cases hb : invertible_on b (FV p.1)
        all_goals simp only [composable_step,composable_one,hu,ha,hb,not_true_eq_false,
          not_false_eq_true,true_and,false_and,and_true,and_false,if_true,if_false] at hr
        all_goals try contradiction
        all_goals
          obtain ⟨hm,hc⟩ := ih _ res hwt hr
          refine ⟨?_,⟨?_,hc⟩⟩
          · intro x
            simpa [Q,hu,and_assoc,ha,hb,LR_TYPE_SUBST_NIL p.2 hp.2,or_assoc,or_comm,or_left_comm] using hm x
          · simp [composable,hu,ha,hb]
  have hwr : wf_pqs rest := by
    rw [hdep,wf_pqs_APPEND] at hw
    exact hw.2
  obtain ⟨hmem,hrest⟩ := run rest steps res hwr hrun
  refine ⟨hq,hw,init ++ rest,by simpa using hdep,?_,?_⟩
  · intro x
    rw [hmem x,hinit x]
    change (∃ p a b, p ∈ init ∧ _) ∨ (∃ p ∈ rest, Q p x) ↔ _
    simp only [List.mem_append,or_and_right,exists_or]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨p,hp,a,b,he,ha,hn,hy⟩
      exact ⟨p,a,b,hp,he,ha,hn,hy⟩
    · rintro ⟨p,a,b,hp,he,ha,hn,hy⟩
      exact ⟨p,hp,a,b,he,ha,hn,hy⟩
  · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
    intro p hp
    exact (List.mem_append.mp hp).elim
      ((_root_.Aux.M15PartA.every_mem _ _).mp hcomp p)
      ((_root_.Aux.M15PartA.every_mem _ _).mp hrest p)

/- HOL4: is_const_or_type q /\ wf_pqs dep
  /\ composable_step q dep [] = INL res
  ==> composable_step_inv q dep [] res -/
theorem composable_step_imp_INL' (q : Node) (dep : List (Node × Node)) (res : List Node) :
    is_const_or_type q ∧ wf_pqs dep ∧ composable_step q dep [] = Sum.inl res →
      composable_step_inv q dep [] res := by
  intro h
  exact composable_step_imp_INL dep dep res q [] ⟨composable_step_init q dep ⟨h.1, h.2.1⟩, h.2.2⟩

/- HOL4: ⊢ ∀res q dep. is_const_or_type q ∧ wf_pqs dep ∧ composable_step q dep [] = INL res ⇒ (∀x. MEM x res ⇔ ∃p s_q s_p. MEM p dep ∧ unify_LR q (FST p) = SOME (s_q,s_p) ∧ invertible_on s_q (FV q) ∧ (¬invertible_on s_p (FV (FST p)) ⇒ x = LR_TYPE_SUBST s_p (SND p)) ∧ (invertible_on s_p (FV (FST p)) ⇒ x = SND p)) ∧ EVERY (λp. composable q (FST p)) dep -/
theorem composable_step_sound_INL :
    ∀ res q dep, is_const_or_type q ∧ wf_pqs dep ∧ composable_step q dep [] = Sum.inl res →
      (∀ x, MEM x res ↔ ∃ p s_q s_p, MEM p dep ∧ unify_LR q (Prod.fst p) = some (s_q, s_p) ∧
        invertible_on s_q (FV q) ∧ (¬ invertible_on s_p (FV (Prod.fst p)) →
        x = LR_TYPE_SUBST s_p (Prod.snd p)) ∧ (invertible_on s_p (FV (Prod.fst p)) → x = Prod.snd p)) ∧
  EVERY (fun p => composable q (Prod.fst p)) dep := by
  intro res q dep h
  obtain ⟨_, _, init, he, hm, hc⟩ := composable_step_imp_INL' q dep res h
  simp only [List.append_nil] at he
  subst init
  exact ⟨hm, hc⟩

/- HOL4: !q dep res. is_const_or_type q /\ wf_pqs dep
  /\ composable_step q dep [] = INL res ==> EVERY is_const_or_type res -/
theorem composable_step_sound_INL_is_const_or_type :
    ∀ q dep res, is_const_or_type q ∧ wf_pqs dep ∧ composable_step q dep [] = Sum.inl res →
      EVERY is_const_or_type res := by
  intro q dep res h
  apply (_root_.Aux.M15PartA.every_mem _ _).mpr
  intro x hx
  obtain ⟨p, a, b, hp, hu, ha, hn, hy⟩ := (composable_step_sound_INL res q dep h).1 x |>.mp hx
  have hw := (_root_.Aux.M15PartA.every_mem _ _).mp h.2.1 p hp
  by_cases hi : invertible_on b (FV p.1)
  · rw [hy hi]; exact hw.2
  · rw [hn hi]; exact LR_TYPE_SUBST_type_preserving p.2 b hw.2

/- HOL4: !dep' dep q step. composable_step_inv q dep dep' step
  /\ EVERY (λp. composable q (FST p)) dep
  ==> ?res. composable_step q dep' step = INL res -/
theorem composable_step_complete_INL' :
    ∀ dep' dep q step, composable_step_inv q dep dep' step ∧ EVERY (fun p => composable q (Prod.fst p)) dep →
      ∃ res, composable_step q dep' step = Sum.inl res := by
  rintro rest dep q step ⟨⟨hq, hw, pre, he, hm, hpre⟩, hc⟩
  have hwr : wf_pqs rest := (_root_.Aux.M15PartA.every_mem _ _).mpr fun x hx =>
    (_root_.Aux.M15PartA.every_mem _ _).mp hw x (he ▸ List.mem_append_right pre hx)
  have hcr : EVERY (fun p => composable q p.1) rest :=
    (_root_.Aux.M15PartA.every_mem _ _).mpr fun x hx =>
      (_root_.Aux.M15PartA.every_mem _ _).mp hc x (he ▸ List.mem_append_right pre hx)
  clear hm hpre he hw hc pre dep
  induction rest generalizing step with
  | nil => exact ⟨step, rfl⟩
  | cons p rest ih =>
    change (is_const_or_type p.1 ∧ is_const_or_type p.2) ∧ wf_pqs rest at hwr
    change composable q p.1 ∧ EVERY (fun p => composable q p.1) rest at hcr
    cases ho : composable_one q p.1 with
    | Ignore => simpa [composable_step, ho] using ih step hwr.2 hcr.2
    | Continue s => simpa [composable_step, ho] using ih (LR_TYPE_SUBST s p.2 :: step) hwr.2 hcr.2
    | Uncomposable =>
      exact ((composable_one_uncomposable p.1 q (by simp [wf_pqs, EVERY, hq, hwr.1.1])).mp ho hcr.1).elim

/- HOL4: !dep q. is_const_or_type q ∧ wf_pqs dep
    /\ EVERY (λp. composable q (FST p)) dep
  ==> ?res. composable_step q dep [] = INL res -/
theorem composable_step_complete_INL :
    ∀ dep q, is_const_or_type q ∧ wf_pqs dep ∧ EVERY (fun p => composable q (Prod.fst p)) dep →
      ∃ res, composable_step q dep [] = Sum.inl res := by
  rintro dep q ⟨hq, hw, hc⟩
  exact composable_step_complete_INL' dep dep q [] ⟨composable_step_init q dep ⟨hq, hw⟩, hc⟩

/- HOL4: !dep p q steps. is_const_or_type q /\ wf_pqs dep
  /\ composable_step q dep steps = INR p
  ==> composable_step_inv_INR q p dep -/
theorem composable_step_sound_INR :
    ∀ dep p q steps, is_const_or_type q ∧ wf_pqs dep ∧ composable_step q dep steps = Sum.inr p →
      composable_step_inv_INR q p dep := by
  intro dep
  induction dep with
  | nil => simp [composable_step]
  | cons a dep ih =>
    rintro p q steps ⟨hq, hw, hr⟩
    change (is_const_or_type a.1 ∧ is_const_or_type a.2) ∧ wf_pqs dep at hw
    have hc : composable_one q a.1 = Uncomposable ↔ ¬ composable q a.1 :=
      composable_one_uncomposable a.1 q (by simp [wf_pqs, EVERY, hq, hw.1.1])
    cases ho : composable_one q a.1 with
    | Uncomposable =>
      simp only [composable_step, ho, Sum.inr.injEq] at hr
      subst p
      exact ⟨[], dep, rfl, hc.mp ho, by trivial⟩
    | Ignore =>
      simp only [composable_step, ho] at hr
      obtain ⟨pre, suff, he, hn, hall⟩ := ih p q steps ⟨hq, hw.2, hr⟩
      refine ⟨a::pre, suff, by simp [he], hn, ?_⟩
      constructor
      · apply Classical.byContradiction
        intro hn
        have hu := hc.mpr hn
        rw [ho] at hu
        cases hu
      · exact hall
    | Continue s =>
      simp only [composable_step, ho] at hr
      obtain ⟨pre, suff, he, hn, hall⟩ := ih p q (LR_TYPE_SUBST s a.2::steps) ⟨hq, hw.2, hr⟩
      refine ⟨a::pre, suff, by simp [he], hn, ?_⟩
      constructor
      · apply Classical.byContradiction
        intro hn
        have hu := hc.mpr hn
        rw [ho] at hu
        cases hu
      · exact hall

/- HOL4: !dep q p steps. is_const_or_type q /\ wf_pqs dep
  ==> (composable_step q dep steps = INR p <=> composable_step q dep [] = INR p) -/
theorem composable_step_INR_eq :
    ∀ dep q p steps, is_const_or_type q ∧ wf_pqs dep → (composable_step q dep steps = Sum.inr p ↔
        composable_step q dep [] = Sum.inr p) := by
  have aux : ∀ dep q p s t, composable_step q dep s = Sum.inr p ↔ composable_step q dep t = Sum.inr p := by
    intro dep
    induction dep with
    | nil => simp [composable_step]
    | cons a dep ih =>
      intro q p s t
      cases ho : composable_one q a.1 <;> simp only [composable_step, ho]
      · exact ih q p _ _
      · exact ih q p _ _
  intro dep q p steps _
  exact aux dep q p steps []

/- HOL4: !dep p q. is_const_or_type q /\ wf_pqs dep
  /\ composable_step_inv_INR q p dep
  ==> ?p. composable_step q dep [] = INR p -/
theorem composable_step_complete_INR' :
    ∀ dep p q, is_const_or_type q ∧ wf_pqs dep ∧ composable_step_inv_INR q p dep →
      ∃ p, composable_step q dep [] = Sum.inr p := by
  rintro dep p q ⟨hq, hw, pre, suff, he, hn, hc⟩
  cases hr : composable_step q dep [] with
  | inr r => exact ⟨r, rfl⟩
  | inl res =>
    have hall := (composable_step_sound_INL res q dep ⟨hq, hw, hr⟩).2
    have hm : p ∈ dep := by simp [he]
    exact (hn ((_root_.Aux.M15PartA.every_mem _ _).mp hall p hm)).elim

/- HOL4: !dep p q steps. is_const_or_type q /\ wf_pqs dep
  /\ composable_step_inv_INR q p dep
  ==> composable_step q dep steps = INR p -/
theorem composable_step_complete_INR :
    ∀ dep p q steps, is_const_or_type q ∧ wf_pqs dep ∧ composable_step_inv_INR q p dep →
      composable_step q dep steps = Sum.inr p := by
  intro dep p q steps
  rintro ⟨hq, hw, pre, suff, he, hn, hc⟩
  subst dep
  induction pre generalizing steps with
  | nil =>
    have ho := (composable_one_uncomposable p.1 q (by
      have hh := (_root_.Aux.M15PartA.every_mem _ _).mp hw p (by simp)
      simp [wf_pqs, EVERY, hq, hh.1])).mpr hn
    simp [composable_step, ho]
  | cons a pre ih =>
    change (is_const_or_type a.1 ∧ is_const_or_type a.2) ∧ wf_pqs (pre ++ [p] ++ suff) at hw
    change composable q a.1 ∧ EVERY (fun x => composable q x.1) pre at hc
    cases ho : composable_one q a.1 with
    | Ignore => simpa [composable_step, ho] using ih steps hc.2 hw.2
    | Continue s => simpa [composable_step, ho] using ih (LR_TYPE_SUBST s a.2::steps) hc.2 hw.2
    | Uncomposable =>
      exact ((composable_one_uncomposable a.1 q (by simp [wf_pqs, EVERY, hq, hw.1.1])).mp ho hc.1).elim

/- HOL4: !dep q. is_const_or_type q ∧ wf_pqs dep
  ==>
    EVERY (λp. composable q (FST p)) dep
  = ?res. composable_step q dep [] = INL res
    /\ !x. MEM x res <=>
         ?p s_q s_p.
           MEM p dep ∧ unify_LR q (FST p) = SOME (s_q,s_p) /\
           invertible_on s_q (FV q) /\
           (¬invertible_on s_p (FV (FST p)) ==> x = LR_TYPE_SUBST s_p (SND p)) /\
           (invertible_on s_p (FV (FST p)) ==> x = SND p) -/
theorem composable_step_eq_INL :
    ∀ dep q, is_const_or_type q ∧ wf_pqs dep → (EVERY (fun p => composable q (Prod.fst p)) dep ↔
        ∃ res, composable_step q dep [] = Sum.inl res ∧ ∀ x, MEM x res ↔
      ∃ p s_q s_p, MEM p dep ∧ unify_LR q (Prod.fst p) = some (s_q, s_p) ∧ invertible_on s_q (FV q) ∧
      (¬ invertible_on s_p (FV (Prod.fst p)) → x = LR_TYPE_SUBST s_p (Prod.snd p)) ∧
      (invertible_on s_p (FV (Prod.fst p)) → x = Prod.snd p)) := by
  rintro dep q ⟨hq, hw⟩
  constructor
  · intro hc
    obtain ⟨res, hr⟩ := composable_step_complete_INL dep q ⟨hq, hw, hc⟩
    exact ⟨res, hr, (composable_step_sound_INL res q dep ⟨hq, hw, hr⟩).1⟩
  · rintro ⟨res, hr, _⟩
    exact (composable_step_sound_INL res q dep ⟨hq, hw, hr⟩).2

/- HOL4: !dep p q steps. is_const_or_type q /\ wf_pqs dep
  ==> (composable_step q dep steps = INR p <=> composable_step_inv_INR q p dep) -/
theorem composable_step_eq_INR :
    ∀ dep p q steps, is_const_or_type q ∧ wf_pqs dep → (composable_step q dep steps = Sum.inr p ↔
        composable_step_inv_INR q p dep) := by
  rintro dep p q steps ⟨hq, hw⟩
  exact ⟨fun h => composable_step_sound_INR dep p q steps ⟨hq, hw, h⟩,
    fun h => composable_step_complete_INR dep p q steps ⟨hq, hw, h⟩⟩

/- HOL4: !dep x y res s. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ MEM (x,y) dep
  /\ composable_step (LR_TYPE_SUBST s x) dep [] = INL res
  ==> ?x. MEM x res /\ equiv x (LR_TYPE_SUBST s y) -/
theorem composable_INL_MEM :
    ∀ dep x y res s, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧ MEM (x, y) dep ∧
      composable_step (LR_TYPE_SUBST s x) dep [] = Sum.inl res → ∃ x, MEM x res ∧ equiv x (LR_TYPE_SUBST s y) := by
  rintro dep x y res s ⟨hw,hm,hxy,hr⟩
  have hwt := (_root_.Aux.M15PartA.every_mem _ _).mp hw (x,y) hxy
  have hwx := LR_TYPE_SUBST_type_preserving x s hwt.1
  have hex := (unify_LR_complete (LR_TYPE_SUBST s x) x ⟨hwx,hwt.1⟩).mpr
    (orth_LR_simps2 x s hwt.1)
  cases hu : unify_LR (LR_TYPE_SUBST s x) x with
  | none => simp [hu,IS_SOME] at hex
  | some v =>
    obtain ⟨a,b⟩ := v
    have he := unify_LR_LR_TYPE_SUBST x s b a ⟨hwt.1,hu⟩
    have ha := (invertible_on_equiv_ts_on_FV a (LR_TYPE_SUBST s x) hwx).mpr
      ((equiv_ts_on_symm _ _ _).mp he.1)
    have hsub : SUBSET (LIST_TO_SET (FV y)) (LIST_TO_SET (FV x)) := by
      exact (_root_.Aux.M15PartA.every_mem _ _).mp (hm x y hxy)
    have hysb := equiv_ts_on_subset s b (FV x) (FV y) ⟨he.2,hsub⟩
    have hmem := (composable_step_sound_INL res (LR_TYPE_SUBST s x) dep ⟨hwx,hw,hr⟩).1
    by_cases hb : invertible_on b (FV x)
    · refine ⟨y,(hmem y).mpr ⟨(x,y),a,b,hxy,hu,ha,by simp [hb],fun _ => rfl⟩,?_⟩
      apply (equiv_equiv_ts_on2 y s hwt.2).mpr
      apply (equiv_ts_on_symm _ _ _).mp
      exact equiv_ts_on_trans _ _ _ _ ⟨hysb,
        equiv_ts_on_subset b [] (FV x) (FV y)
          ⟨(invertible_on_equiv_ts_on_FV b x hwt.1).mp hb,hsub⟩⟩
    · refine ⟨LR_TYPE_SUBST b y,
        (hmem _).mpr ⟨(x,y),a,b,hxy,hu,ha,fun _ => rfl,by simp [hb]⟩,?_⟩
      exact (equiv_equiv_ts_on y b s hwt.2).mpr ((equiv_ts_on_symm _ _ _).mp hysb)

/- HOL4: !dep rs pqs res y. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ path_starting_at (CURRY $ set dep) 0 rs pqs
  /\ composable_step (LR_TYPE_SUBST (LAST rs) (SND $ LAST pqs)) dep [] = INL res
  /\ MEM y res
  ==> ?y' rs' s'. path_starting_at (CURRY $ set dep) 0 (rs++[rs']) (pqs ++ [y'])
    /\ var_renaming s' /\ is_const_or_type y
    /\ LR_TYPE_SUBST s' y = LR_TYPE_SUBST rs' (SND y')
    /\ LR_TYPE_SUBST (LAST rs) (SND $ LAST pqs) = LR_TYPE_SUBST rs' (FST y') -/
theorem path_starting_at_composable_step :
    ∀ dep rs pqs res y, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      path_starting_at (CURRY (LIST_TO_SET dep)) 0 rs pqs ∧
      composable_step (LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs))) dep [] = Sum.inl res ∧ MEM y res →
      ∃ y' rs' s', path_starting_at (CURRY (LIST_TO_SET dep)) 0 (rs ++ [rs']) (pqs ++ [y']) ∧
      var_renaming s' ∧ is_const_or_type y ∧ LR_TYPE_SUBST s' y = LR_TYPE_SUBST rs' (Prod.snd y') ∧
      LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs)) = LR_TYPE_SUBST rs' (Prod.fst y') := by
  rintro dep rs ps res y ⟨hw, hm, hp, hc, hy⟩
  have hps : ps ≠ [] := by
    intro he
    have hh := (path_starting_at_LENGTH _ 0 rs ps hp).1
    simp [he] at hh
  have hlast := (_root_.Aux.M15PartA.every_mem _ _).mp hp.1 _
    (_root_.Aux.M15PartA.last_mem ps hps)
  let q := LR_TYPE_SUBST (LAST rs) (LAST ps).2
  have hq : is_const_or_type q := LR_TYPE_SUBST_type_preserving _ _ hlast.2
  obtain ⟨pq, a, b, hmem, hu, ha, hn, hi⟩ :=
    ((composable_step_sound_INL res q dep ⟨hq, hw, hc⟩).1 y).mp hy
  have hpq := (_root_.Aux.M15PartA.every_mem _ _).mp hw pq hmem
  obtain ⟨e, he, hqe⟩ := unify_LR_invertible_on q pq.1 a b ⟨hu, ha, hpq.1, hq⟩
  let r := MAP (PAIR_MAP (TYPE_SUBST e) I) b ++ e
  have hb : q = LR_TYPE_SUBST r pq.1 :=
    hqe.trans (LR_TYPE_SUBST_compose b e pq.1 hpq.1)
  have hpnew := _root_.Aux.M15PartA.path_append _ rs ps r pq hp hpq hmem hb
  have hyw : is_const_or_type y := (_root_.Aux.M15PartA.every_mem _ _).mp
    (composable_step_sound_INL_is_const_or_type q dep res ⟨hq, hw, hc⟩) y hy
  suffices hex : ∃ s, var_renaming s ∧ LR_TYPE_SUBST s y = LR_TYPE_SUBST r pq.2 by
    obtain ⟨s, hs, hy⟩ := hex
    exact ⟨pq, r, s, hpnew, hs, hyw, hy, hb⟩
  by_cases hib : invertible_on b (FV pq.1)
  · have hey := hi hib
    subst y
    have hsub : SUBSET (LIST_TO_SET (FV pq.2)) (LIST_TO_SET (FV pq.1)) :=
      (_root_.Aux.M15PartA.every_mem _ _).mp (hm _ _ hmem)
    have hbe := equiv_ts_on_subset b [] (FV pq.1) (FV pq.2)
      ⟨(invertible_on_equiv_ts_on_FV b pq.1 hpq.1).mp hib, hsub⟩
    have hre : equiv_ts_on r [] (FV pq.2) := equiv_ts_on_trans _ _ _ _
      ⟨⟨e, he, equal_ts_on_refl _ _⟩, hbe⟩
    obtain ⟨s, hs, hh⟩ := (equiv_ts_on_FV r [] pq.2 hpq.2).mp hre
    exact ⟨s, hs, by rw [LR_TYPE_SUBST_NIL pq.2 hpq.2] at hh; exact hh.symm⟩
  · exact ⟨e, he, by rw [hn hib]; exact LR_TYPE_SUBST_compose b e pq.2 hpq.2⟩

/- HOL4: !dep rs pqs res y. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ path_starting_at (CURRY $ set dep) 0 rs pqs
  /\ is_const_or_type y
  /\ composable_step (LR_TYPE_SUBST (LAST rs) (SND $ LAST pqs)) dep [] = INL res
  ==> (?s'. var_renaming s' /\ MEM (LR_TYPE_SUBST s' y) res)
    = ?y' rs' s'. path_starting_at (CURRY $ set dep) 0 (rs++[rs']) (pqs ++ [y'])
    /\ var_renaming s' /\ is_const_or_type y
    /\ LR_TYPE_SUBST s' y = LR_TYPE_SUBST rs' (SND y')
    /\ LR_TYPE_SUBST (LAST rs) (SND $ LAST pqs) = LR_TYPE_SUBST rs' (FST y') -/
theorem path_starting_at_composable_step' :
    ∀ dep rs pqs res y, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      path_starting_at (CURRY (LIST_TO_SET dep)) 0 rs pqs ∧ is_const_or_type y ∧
      composable_step (LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs))) dep [] = Sum.inl res →
      ((∃ s', var_renaming s' ∧ MEM (LR_TYPE_SUBST s' y) res) ↔
        ∃ y' rs' s', path_starting_at (CURRY (LIST_TO_SET dep)) 0 (rs ++ [rs']) (pqs ++ [y']) ∧
      var_renaming s' ∧ is_const_or_type y ∧ LR_TYPE_SUBST s' y = LR_TYPE_SUBST rs' (Prod.snd y') ∧
      LR_TYPE_SUBST (LAST rs) (Prod.snd (LAST pqs)) = LR_TYPE_SUBST rs' (Prod.fst y')) := by
  rintro dep rs ps res y ⟨hw, hm, hp, hyw, hc⟩
  constructor
  · rintro ⟨a, ha, hmem⟩
    obtain ⟨pq, r, b, hpn, hb, hzw, hze, hboundary⟩ :=
      path_starting_at_composable_step dep rs ps res (LR_TYPE_SUBST a y) ⟨hw,hm,hp,hc,hmem⟩
    have hpq := (_root_.Aux.M15PartA.every_mem _ _).mp hpn.1 pq (by simp)
    have hrt := LR_TYPE_SUBST_type_preserving pq.2 r hpq.2
    obtain ⟨s, hs, he⟩ := equiv_trans (LR_TYPE_SUBST r pq.2) (LR_TYPE_SUBST a y) y
      ⟨hrt,hzw,hyw,⟨b,hb,hze.symm⟩,⟨a,ha,rfl⟩⟩
    exact ⟨pq,r,s,hpn,hs,hyw,he.symm,hboundary⟩
  · rintro ⟨pq,r,s,hpn,hs,_,he,hboundary⟩
    have hdep : MEM pq dep := (_root_.Aux.M15PartA.every_mem _ _).mp
      hpn.2.2.2.1 pq (by simp)
    have hpq := (_root_.Aux.M15PartA.every_mem _ _).mp hw pq hdep
    obtain ⟨z,hz,hze⟩ := composable_INL_MEM dep pq.1 pq.2 res r
      ⟨hw,hm,hdep,by rw [← hboundary]; exact hc⟩
    have hrt := LR_TYPE_SUBST_type_preserving pq.2 r hpq.2
    have hzw := equiv_is_const_or_type _ z ⟨hrt,hze⟩
    obtain ⟨e,he',hzy⟩ := equiv_trans z (LR_TYPE_SUBST r pq.2) y
      ⟨hzw,hrt,hyw,hze,⟨s,hs,he.symm⟩⟩
    exact ⟨e,he',by rw [← hzy]; exact hz⟩

/- HOL4: !dep k x y z res. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ has_path_to (CURRY $ set dep) k x y
  /\ composable_step y dep [] = INL res
  /\ MEM z res
  ==> has_path_to (CURRY $ set dep) (SUC k) x z -/
theorem has_path_to_composable_step :
    ∀ dep k x y z res, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      has_path_to (CURRY (LIST_TO_SET dep)) k x y ∧ composable_step y dep [] = Sum.inl res ∧ MEM z res →
      has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ k) x z := by
  rintro dep k x y z res ⟨hw,hm,hpath,hs,hz⟩
  obtain ⟨rs,ps,hp,hl,hx,e,he,hy⟩ := (has_path_to_eq _ _ _ _).mp hpath
  have hrslen := hp.2.2.1
  have hlen := (path_starting_at_LENGTH _ 0 rs ps hp).1
  change 0 < ps.length at hlen
  have hps : ps ≠ [] := by
    intro hempty
    have hh : ps.length = 0 := by rw [hempty]; rfl
    omega
  have hrs : rs ≠ [] := by
    intro hempty
    have hh : rs.length = 0 := by rw [hempty]; rfl
    omega
  have hwp := (_root_.Aux.M15PartA.every_mem _ _).mp hp.1 _ (_root_.Aux.M15PartA.last_mem ps hps)
  let f : Subst → Subst := fun s => MAP (PAIR_MAP (TYPE_SUBST e) I) s ++ e
  have hp' := path_starting_at_var_renaming 0 rs ps (CURRY (LIST_TO_SET dep)) e ⟨he,hp⟩
  change path_starting_at _ 0 (rs.map f) ps at hp'
  have hend : LR_TYPE_SUBST (LAST (rs.map f)) (LAST ps).2 = y := by
    rw [_root_.Aux.M15PartA.last_map f rs hrs]
    dsimp only [f]
    exact (LR_TYPE_SUBST_compose (LAST rs) e (LAST ps).2 hwp.2).symm.trans hy.symm
  obtain ⟨pq,r,e',hpnew,he',hwz,hez,_⟩ := path_starting_at_composable_step dep (rs.map f) ps res z
    ⟨hw,hm,hp',by rw [hend]; exact hs,hz⟩
  apply (has_path_to_eq _ _ _ _).mpr
  refine ⟨rs.map f ++ [r],ps ++ [pq],hpnew,?_,?_,?_⟩
  · change k+1 = (ps ++ [pq]).length
    simpa only [List.length_append,List.length_cons,List.length_nil] using congrArg (fun n => n+1) hl
  · have hhd : HD (ps ++ [pq]) = HD ps := by cases ps <;> simp_all [HD]
    simpa only [hhd] using hx
  · rw [(FRONT_LAST_APPEND (rs.map f) r).2,(FRONT_LAST_APPEND ps pq).2]
    exact equiv_symm_imp _ _ ⟨hwz,e',he',hez.symm⟩

/- HOL4: composable_len dep 0 -/
theorem composable_len_simps (dep : Node → Node → Prop) :
    composable_len dep 0 := by
  intro x y p h
  exact (has_path_to_simps dep x y h.1).elim

/- HOL4: !dep. wf_pqs dep /\ monotone (CURRY $ set dep)
  ==> composable_len (CURRY $ set dep) 1 =
    !q p s_q s_p. MEM q dep /\ MEM p dep
      ==> composable (SND q) (FST p) -/
theorem composable_len_ONE {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ dep, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) → (composable_len (CURRY (LIST_TO_SET dep)) 1 ↔
        ∀ q p (s_q : α) (s_p : β), MEM q dep ∧ MEM p dep → composable (Prod.snd q) (Prod.fst p)) := by
  rintro dep ⟨hw, hm⟩
  constructor
  · rintro h q p _ _ ⟨hq, hp⟩
    have hwq := (_root_.Aux.M15PartA.every_mem _ _).mp hw q hq
    exact h q.1 q.2 p ⟨(has_path_to_ONE _ _ _ hm).mpr
      ⟨q.2, hq, equiv_refl _ hwq.2, hwq.1, hwq.2, hwq.2⟩, hp⟩
  · intro h x y p hp
    obtain ⟨z, hz, ⟨s, hs, hzy⟩, hx, hwz, hwy⟩ := (has_path_to_ONE _ _ _ hm).mp hp.1
    have hwp := (_root_.Aux.M15PartA.every_mem _ _).mp hw p hp.2
    have hc := h (x,z) p (Classical.choice inferInstance) (Classical.choice inferInstance) ⟨hz, hp.2⟩
    change composable z p.1 at hc
    rw [hzy] at hc
    exact (composable_var_renaming1 s y p.1 ⟨hwy, hwp.1, hs⟩).mp hc

/- HOL4: !dep. wf_dep dep ==> composable_dep dep = !n. composable_len dep n -/
theorem composable_dep_composable_len :
    ∀ dep, wf_dep dep → (composable_dep dep ↔ ∀ n, composable_len dep n) := by
  intro dep hd
  rw [composable_dep_eq' dep hd]
  constructor
  · intro h n x y p hp
    exact h n x y p.1 p.2 ⟨hp.2, hp.1⟩
  · intro h n x y p q hp
    exact h n x y (p,q) ⟨hp.2, hp.1⟩

/- HOL4: !dep. wf_dep dep
  /\ monotone dep
  /\ FINITE $ UNCURRY dep
  /\ (!n. composable_len dep n)
  /\ (!n. ~cyclic_len dep n)
  ==> terminating $ TC $ subst_clos dep -/
theorem algorithm_justification :
    ∀ dep, wf_dep dep ∧ monotone dep ∧ FINITE (UNCURRY dep) ∧ (∀ n, composable_len dep n) ∧
      (∀ n, ¬ cyclic_len dep n) → terminating (TC (subst_clos dep)) := by
  rintro dep ⟨hw, hm, hf, hc, hn⟩
  apply Classical.byContradiction
  intro ht
  have hy := not_terminating_imp_cyclic dep ⟨hm, (composable_dep_composable_len dep hw).mpr hc, hw, hf, ht⟩
  obtain ⟨n, hn'⟩ := (cyclic_until dep hw).mp hy
  exact hn n hn'

/- HOL4: !a b c x. dep_step a b c = INR x
  ==> ~NULL a /\ ((?p q q'. x = Non_comp_step (p,q,q'))
  \/ (?p q q'. x = Cyclic_step (p,q,q'))) -/
theorem dep_step_INR_imp :
    ∀ a b c x, dep_step a b c = Sum.inr x →
      ¬ NULL a ∧ ((∃ p q q', x = Non_comp_step (p, q, q')) ∨ ∃ p q q', x = Cyclic_step (p, q, q')) := by
  intro dep rest
  induction rest with
  | nil => simp [dep_step]
  | cons pq rest ih =>
    intro acc x h
    have hn : ¬ NULL dep := by
      intro he
      have he : dep = [] := by cases dep <;> simp_all [NULL]
      subst dep
      have hz : ∀ rest acc, dep_step [] rest acc = Sum.inl acc := by
        intro rest
        induction rest with
        | nil => intro acc; rfl
        | cons a rest ih => intro acc; simpa [dep_step, composable_step, FILTER] using ih acc
      rw [hz] at h
      cases h
    cases hc : composable_step pq.2 dep [] with
    | inr r =>
      simp only [dep_step, hc, Sum.inr.injEq] at h
      exact ⟨hn, Or.inl ⟨pq.1, pq.2, r, h.symm⟩⟩
    | inl xs =>
      simp only [dep_step, hc] at h
      split at h
      · exact ih _ x h
      · exact ⟨hn, Or.inr ⟨pq.1, pq.2, _, (Sum.inr.inj h).symm⟩⟩

/- HOL4: (!dep deps deps' k. ~(dep_step dep deps deps' = INR $ Acyclic k))
  /\ (!dep deps deps'. ~(dep_step dep deps deps' = INR $ Maybe_cyclic)) -/
theorem dep_step_INR :
    (∀ dep deps deps' k, dep_step dep deps deps' ≠ Sum.inr (Acyclic k)) ∧
      ∀ dep deps deps', dep_step dep deps deps' ≠ Sum.inr Maybe_cyclic := by
  constructor
  · intro dep deps deps' k h
    obtain ⟨_, hc | hc⟩ := dep_step_INR_imp dep deps deps' _ h
    · obtain ⟨p,q,r,he⟩ := hc; cases he
    · obtain ⟨p,q,r,he⟩ := hc; cases he
  · intro dep deps deps' h
    obtain ⟨_, hc | hc⟩ := dep_step_INR_imp dep deps deps' _ h
    · obtain ⟨p,q,r,he⟩ := hc; cases he
    · obtain ⟨p,q,r,he⟩ := hc; cases he

/- HOL4: !dep rest dep'dep res. wf_pqs (dep ++ rest ++ dep'dep)
    /\ dep_step dep rest dep'dep = INL res
    ==>
      !q. MEM q rest ==>
        ?extd. composable_step (SND q) dep [] = INL extd /\
        EVERY ($~ o UNCURRY is_instance_LR) (MAP (λx. (FST q,x)) extd) -/
theorem dep_step_INL_imp :
    ∀ dep rest dep'dep res, wf_pqs (dep ++ rest ++ dep'dep) ∧ dep_step dep rest dep'dep = Sum.inl res →
      ∀ q, MEM q rest → ∃ extd, composable_step (Prod.snd q) dep [] = Sum.inl extd ∧
      EVERY (Not ∘ UNCURRY is_instance_LR) (MAP (fun x => (Prod.fst q, x)) extd) := by
  have aux : ∀ dep rest acc res, dep_step dep rest acc = Sum.inl res →
      ∀ q ∈ rest, ∃ xs, composable_step q.2 dep [] = Sum.inl xs ∧
        EVERY (Not ∘ UNCURRY is_instance_LR) (MAP (fun x => (q.1, x)) xs) := by
    intro dep rest
    induction rest with
    | nil => simp
    | cons pq rest ih =>
      intro acc res hr q hq
      cases hc : composable_step pq.2 dep [] with
      | inr r => simp [dep_step, hc] at hr
      | inl xs =>
        simp only [dep_step, hc] at hr
        split at hr
        next hf =>
          rcases List.mem_cons.mp hq with rfl | hq
          · refine ⟨xs, hc, ?_⟩
            have hn := (_root_.Aux.M15PartA.filter_nil _ _).mp hf
            simpa only [← is_instance_LR_equiv] using hn
          · exact ih _ res hr q hq
        next => contradiction
  intro dep rest acc res h
  exact aux dep rest acc res h.2

/- HOL4: !dep rest dep'dep dep' res.
    dep_step_inv dep dep' rest dep'dep
    /\ dep_step dep rest dep'dep = INL res
    ==> dep_step_inv dep dep' [] res -/
theorem dep_step_sound_INL' :
    ∀ dep rest dep'dep dep' res, dep_step_inv dep dep' rest dep'dep ∧
      dep_step dep rest dep'dep = Sum.inl res → dep_step_inv dep dep' [] res := by
  intro dep rest
  induction rest with
  | nil =>
    rintro acc orig res ⟨hi, hs⟩
    have he : acc = res := Sum.inl.inj hs
    exact he ▸ hi
  | cons pq rest ih =>
    rintro acc orig res ⟨hi, hs⟩
    cases hc : composable_step pq.2 dep [] with
    | inr z => simp [dep_step, hc] at hs
    | inl xs =>
      simp only [dep_step, hc] at hs
      split at hs
      next hf =>
        obtain ⟨hwacc, hworig, hall, init, he, hmem⟩ := hi
        have hpq : pq ∈ orig := by simp [he]
        have hwparts := (wf_pqs_APPEND _ _).mp hworig
        have hwd := ((wf_pqs_APPEND _ _).mp hwparts.1).1
        have hwpq : is_const_or_type pq.1 ∧ is_const_or_type pq.2 := hwparts.2.1
        have hwxs := composable_step_sound_INL_is_const_or_type pq.2 dep xs ⟨hwpq.2, hwd, hc⟩
        obtain ⟨ys, hy, hnot⟩ := hall pq hpq
        have hexy : ys = xs := Sum.inl.inj (hy.symm.trans hc)
        subst ys
        apply ih (acc ++ xs.map (fun y => (pq.1,y))) orig res ⟨?_, hs⟩
        refine ⟨(wf_pqs_APPEND _ _).mpr ⟨hwacc, ?_⟩,
          (wf_pqs_APPEND _ _).mpr ⟨hwparts.1, hwparts.2.2⟩, hall, init ++ [pq], ?_, ?_⟩
        · apply (_root_.Aux.M15PartA.every_mem _ _).mpr
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact ⟨hwpq.1, (_root_.Aux.M15PartA.every_mem _ _).mp hwxs y hy⟩
        · simpa only [List.append_assoc, List.singleton_append] using he
        · intro x
          constructor
          · intro hx
            rcases List.mem_append.mp hx with hx | hx
            · obtain ⟨q, ys, hq, hqx, hcs, hxy, hn⟩ := (hmem x).mp hx
              exact ⟨q, ys, List.mem_append_left _ hq, hqx, hcs, hxy, hn⟩
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              exact ⟨pq, xs, by simp, rfl, hc, hy, hnot⟩
          · rintro ⟨q, ys, hq, hqx, hcs, hxy, hn⟩
            rcases List.mem_append.mp hq with hq | hq
            · exact List.mem_append_left _ ((hmem x).mpr ⟨q, ys, hq, hqx, hcs, hxy, hn⟩)
            · have heq : q = pq := by simpa using hq
              subst q
              have heys : ys = xs := Sum.inl.inj (hcs.symm.trans hc)
              subst ys
              exact List.mem_append_right _ (List.mem_map.mpr ⟨x.2, hxy, Prod.ext hqx rfl⟩)
      next hf => contradiction

/- HOL4: !dep dep' res. wf_pqs (dep ++ dep')
  /\ dep_step dep dep' [] = INL res
  ==> dep_step_inv dep dep' [] res -/
theorem dep_step_sound_INL :
    ∀ dep dep' res, wf_pqs (dep ++ dep') ∧ dep_step dep dep' [] = Sum.inl res → dep_step_inv dep dep' [] res := by
  rintro dep dep' res ⟨hw, hr⟩
  apply dep_step_sound_INL' dep dep' [] dep' res ⟨?_, hr⟩
  refine ⟨by trivial, ?_, ?_, [], by simp, ?_⟩
  · rw [wf_pqs_APPEND] at hw
    exact (wf_pqs_APPEND _ _).mpr ⟨(wf_pqs_APPEND _ _).mpr hw, hw.2⟩
  · intro q hq
    exact dep_step_INL_imp dep dep' [] res ⟨by simpa using hw, hr⟩ q hq
  · simp

/- HOL4: ⊢ ∀dep dep' res. wf_pqs (dep ++ dep') ∧ dep_step dep dep' [] = INL res ⇒ wf_pqs res -/
theorem dep_step_wf_pqs :
    ∀ dep dep' res, wf_pqs (dep ++ dep') ∧ dep_step dep dep' [] = Sum.inl res → wf_pqs res := by
  intro dep dep' res h
  exact (dep_step_sound_INL dep dep' res h).1

/- HOL4: !dep rest dep'dep dep'.
  dep_step_inv dep dep' rest dep'dep
  ==> ?res. dep_step dep rest dep'dep = INL res -/
theorem dep_step_complete_INL :
    ∀ dep rest dep'dep dep', dep_step_inv dep dep' rest dep'dep →
      ∃ res, dep_step dep rest dep'dep = Sum.inl res := by
  rintro dep rest acc orig ⟨hwacc, hworig, hall, pre, he, hacc⟩
  have hc : ∀ q ∈ rest, ∃ xs, composable_step q.2 dep [] = Sum.inl xs ∧
      EVERY (fun p => ¬ is_instance_LR p.1 p.2) (xs.map (fun x => (q.1,x))) :=
    fun q hq => hall q (he ▸ List.mem_append_right pre hq)
  clear hwacc hworig hall he hacc pre orig
  induction rest generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons pq rest ih =>
    obtain ⟨xs, hx, hn⟩ := hc pq (by simp)
    have hf : FILTER (Function.uncurry is_instance_LR_compute) (xs.map (fun x => (pq.1,x))) = [] := by
      apply (_root_.Aux.M15PartA.filter_nil _ _).mpr
      simpa only [← is_instance_LR_equiv] using hn
    obtain ⟨res, hr⟩ := ih (acc ++ xs.map (fun x => (pq.1,x))) (fun q hq => hc q (List.mem_cons_of_mem pq hq))
    exact ⟨res, by simpa [dep_step, hx, hf] using hr⟩

/- HOL4: !dep dep'. wf_pqs (dep ++ dep')
  ==>
    (?x. dep_step dep dep' [] = INL x)
    = (!q. MEM q dep' ==>
        ?extd. composable_step (SND q) dep [] = INL extd /\
        EVERY ($~ o UNCURRY is_instance_LR) (MAP (λx. (FST q,x)) extd)) -/
theorem dep_step_eq_INL :
    ∀ dep dep', wf_pqs (dep ++ dep') → ((∃ x, dep_step dep dep' [] = Sum.inl x) ↔ ∀ q, MEM q dep' →
        ∃ extd, composable_step (Prod.snd q) dep [] = Sum.inl extd ∧
      EVERY (Not ∘ UNCURRY is_instance_LR) (MAP (fun x => (Prod.fst q, x)) extd)) := by
  intro dep deps hw
  constructor
  · rintro ⟨res, hr⟩
    exact dep_step_INL_imp dep deps [] res ⟨by simpa using hw, hr⟩
  · intro hall
    apply dep_step_complete_INL dep deps [] deps
    refine ⟨by trivial, ?_, hall, [], by simp, ?_⟩
    · rw [wf_pqs_APPEND] at hw
      exact (wf_pqs_APPEND _ _).mpr ⟨(wf_pqs_APPEND _ _).mpr hw, hw.2⟩
    · simp

/- HOL4: !dep dep' deps. wf_pqs (dep ++ dep')
    /\ (!q. MEM q dep' ==> composable_step (SND q) dep [] = INL [])
    /\ deps = []
  ==> dep_step dep dep' deps = INL [] -/
theorem dep_step_complete_INL_EMPTY :
    ∀ dep dep' deps, wf_pqs (dep ++ dep') ∧ (∀ q, MEM q dep' →
        composable_step (Prod.snd q) dep [] = Sum.inl []) ∧ deps = [] → dep_step dep dep' deps = Sum.inl [] := by
  rintro dep deps acc ⟨hw, hc, rfl⟩
  clear hw
  induction deps with
  | nil => rfl
  | cons pq deps ih =>
    have hh := hc pq (by simp)
    simpa [dep_step, hh, FILTER] using ih (fun q hq => hc q (List.mem_cons_of_mem pq hq))

/- HOL4: !ls f. EXISTS f ls <=> 0 < LENGTH $ FILTER f ls -/
theorem EXISTS_LENGTH_FILTER {α : Type} [Nonempty α] :
    ∀ (ls : List α) f, EXISTS f ls ↔ 0 < LENGTH (FILTER f ls) := by
  intro ls f
  induction ls with
  | nil => simp [EXISTS, FILTER]
  | cons a xs ih => by_cases h : f a <;> simp [EXISTS, FILTER, h, ih]

/- HOL4: !dep rest dep'dep p q y. wf_pqs (dep ++ rest)
  /\ dep_step dep rest dep'dep = INR $ Cyclic_step (p,q,y)
  ==> ?pre suf extd. rest = pre ++ [(p,q)] ++ suf
    /\ (!q. MEM q pre ==>
      ?extd. composable_step (SND q) dep [] = INL extd /\
      ~EXISTS (λx. is_instance_LR  (FST q) x) extd)
    /\ composable_step q dep [] = INL extd
    /\ EXISTS (λx. is_instance_LR p x) extd
    /\ y = HD (FILTER (λx. is_instance_LR p x) extd) -/
theorem dep_step_sound_cyclic_step :
    ∀ dep rest dep'dep p q y, wf_pqs (dep ++ rest) ∧
      dep_step dep rest dep'dep = Sum.inr (Cyclic_step (p, q, y)) →
      ∃ pre suf extd, rest = pre ++ [(p, q)] ++ suf ∧ (∀ q, MEM q pre →
        ∃ extd, composable_step (Prod.snd q) dep [] = Sum.inl extd ∧
      ¬ EXISTS (fun x => is_instance_LR (Prod.fst q) x) extd) ∧ composable_step q dep [] = Sum.inl extd ∧
    EXISTS (fun x => is_instance_LR p x) extd ∧ y = HD (FILTER (fun x => is_instance_LR p x) extd) := by
  rintro dep rest acc p q y ⟨hw, hr⟩
  clear hw
  have hc (p : Node) (xs : List Node) :
      FILTER (Function.uncurry is_instance_LR_compute) (xs.map (fun x => (p,x))) =
        (FILTER (is_instance_LR p) xs).map (fun x => (p,x)) := by
    simpa only [Function.uncurry, ← is_instance_LR_equiv] using
      _root_.Aux.M15PartA.filter_pairs is_instance_LR p xs
  induction rest generalizing acc with
  | nil => simp [dep_step] at hr
  | cons pq rest ih =>
    rcases pq with ⟨a,b⟩
    cases hs : composable_step b dep [] with
    | inr z => simp [dep_step, hs] at hr
    | inl xs =>
      simp only [dep_step, hs, hc] at hr
      split at hr
      next hf =>
        obtain ⟨pre, suf, ys, he, hp, hq, hn, hy⟩ := ih _ hr
        refine ⟨(a,b)::pre, suf, ys, by simp [he], ?_, hq, hn, hy⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · refine ⟨xs, hs, ?_⟩
          intro hex
          have hn := (_root_.Aux.M15PartA.filter_nonempty _ _).mpr hex
          have he : FILTER (is_instance_LR a) xs = [] := List.map_eq_nil_iff.mp hf
          exact hn he
        · exact hp z hz
      next hf =>
        have he := ext_step.Cyclic_step.inj (Sum.inr.inj hr)
        have hpa : a = p := congrArg Prod.fst he
        have hqb : b = q := congrArg (fun x => x.2.1) he
        subst p
        subst q
        have hn : FILTER (is_instance_LR a) xs ≠ [] := by
          intro hz
          exact hf (by simp [hz])
        refine ⟨[], rest, xs, by simp, by simp, hs,
          (_root_.Aux.M15PartA.filter_nonempty _ _).mp hn, ?_⟩
        have hy := congrArg (fun x => x.2.2) he
        cases ht : FILTER (is_instance_LR a) xs with
        | nil => exact (hn ht).elim
        | cons c cs => simpa only [ht, List.map_cons, HD] using hy.symm

/- HOL4: !dep rest dep'dep p q q' pre suf extd. wf_pqs dep
  /\ rest = pre ++ [(p,q)] ++ suf
  /\ (!q. MEM q pre ==>
    ?extd. composable_step (SND q) dep [] = INL extd /\
    ~EXISTS (λx. is_instance_LR  (FST q) x) extd)
  /\ composable_step q dep [] = INL extd
  /\ EXISTS (λx. is_instance_LR p x) extd
  /\ q' = HD (FILTER (λx. is_instance_LR p x) extd)
  ==> dep_step dep rest dep'dep = INR $ Cyclic_step (p,q,q') -/
theorem dep_step_complete_cyclic_step :
    ∀ dep rest dep'dep p q q' pre suf extd, wf_pqs dep ∧ rest = pre ++ [(p, q)] ++ suf ∧ (∀ q, MEM q pre →
        ∃ extd, composable_step (Prod.snd q) dep [] = Sum.inl extd ∧
      ¬ EXISTS (fun x => is_instance_LR (Prod.fst q) x) extd) ∧ composable_step q dep [] = Sum.inl extd ∧
    EXISTS (fun x => is_instance_LR p x) extd ∧ q' = HD (FILTER (fun x => is_instance_LR p x) extd) →
      dep_step dep rest dep'dep = Sum.inr (Cyclic_step (p, q, q')) := by
  rintro dep rest acc p q y pre suf xs ⟨hw, rfl, hp, hs, hx, rfl⟩
  have hc (p : Node) (xs : List Node) :
      FILTER (Function.uncurry is_instance_LR_compute) (xs.map (fun x => (p,x))) =
        (FILTER (is_instance_LR p) xs).map (fun x => (p,x)) := by
    simpa only [Function.uncurry, ← is_instance_LR_equiv] using
      _root_.Aux.M15PartA.filter_pairs is_instance_LR p xs
  induction pre generalizing acc with
  | nil =>
    have hn : FILTER (is_instance_LR p) xs ≠ [] := (_root_.Aux.M15PartA.filter_nonempty _ _).mpr hx
    have hm : (FILTER (is_instance_LR p) xs).map (fun x => (p,x)) ≠ [] := by simpa
    simp only [List.nil_append, List.cons_append, List.nil_append, dep_step, hs, hc, if_neg hm]
    cases he : FILTER (is_instance_LR p) xs with
    | nil => exact (hn he).elim
    | cons a xs => rfl
  | cons pq pre ih =>
    obtain ⟨ys, hy, hn⟩ := hp pq (by simp)
    have hf : FILTER (is_instance_LR pq.1) ys = [] := by
      apply Classical.byContradiction
      intro he
      exact hn ((_root_.Aux.M15PartA.filter_nonempty _ _).mp he)
    simpa only [List.cons_append, dep_step, hy, hc, hf, List.map_nil, if_pos rfl] using
      ih (acc ++ ys.map (fun x => (pq.1,x))) (fun z hz => hp z (by simp [hz]))

/- HOL4: !dep rest p q q' dep'dep. wf_pqs (dep ++ rest) ==>
  (dep_step dep rest dep'dep = INR $ Cyclic_step (p,q,q'))
  = ?pre suf extd. rest = pre ++ [(p,q)] ++ suf
    /\ (!q. MEM q pre ==>
      ?extd. composable_step (SND q) dep [] = INL extd /\
      ~EXISTS (λx. is_instance_LR  (FST q) x) extd)
    /\ composable_step q dep [] = INL extd
    /\ EXISTS (λx. is_instance_LR p x) extd
    /\ q' = HD (FILTER (λx. is_instance_LR p x) extd) -/
theorem dep_step_eq_cyclic_step :
    ∀ dep rest p q q' dep'dep, wf_pqs (dep ++ rest) →
      (dep_step dep rest dep'dep = Sum.inr (Cyclic_step (p, q, q')) ↔
        ∃ pre suf extd, rest = pre ++ [(p, q)] ++ suf ∧ (∀ q, MEM q pre →
        ∃ extd, composable_step (Prod.snd q) dep [] = Sum.inl extd ∧
      ¬ EXISTS (fun x => is_instance_LR (Prod.fst q) x) extd) ∧ composable_step q dep [] = Sum.inl extd ∧
    EXISTS (fun x => is_instance_LR p x) extd ∧ q' = HD (FILTER (fun x => is_instance_LR p x) extd)) := by
  intro dep rest p q y acc hw
  constructor
  · exact fun hs => dep_step_sound_cyclic_step dep rest acc p q y ⟨hw, hs⟩
  · rintro ⟨pre, suf, xs, he, hp, hs, hx, hy⟩
    exact dep_step_complete_cyclic_step dep rest acc p q y pre suf xs
      ⟨((wf_pqs_APPEND _ _).mp hw).1, he, hp, hs, hx, hy⟩

/- HOL4: !dep rest dep'dep p q q'. wf_pqs (dep ++ rest)
  /\ dep_step dep rest dep'dep = INR $ Non_comp_step (p,q,q')
  ==> (?pre suf. rest = pre ++ [(p,q)] ++ suf
  /\ (!pq. MEM pq pre ==>
    ?extd. composable_step (SND pq) dep [] = INL extd /\
    ~(EXISTS (λx. is_instance_LR (FST pq) x) extd))
  /\ composable_step q dep [] = INR q') -/
theorem dep_step_sound_non_comp_step :
    ∀ dep rest dep'dep p q q', wf_pqs (dep ++ rest) ∧
      dep_step dep rest dep'dep = Sum.inr (Non_comp_step (p, q, q')) →
      ∃ pre suf, rest = pre ++ [(p, q)] ++ suf ∧ (∀ pq, MEM pq pre →
        ∃ extd, composable_step (Prod.snd pq) dep [] = Sum.inl extd ∧
      ¬ EXISTS (fun x => is_instance_LR (Prod.fst pq) x) extd) ∧ composable_step q dep [] = Sum.inr q' := by
  rintro dep rest acc p q y ⟨hw, hr⟩
  clear hw
  induction rest generalizing acc with
  | nil => simp [dep_step] at hr
  | cons pq rest ih =>
    rcases pq with ⟨a,b⟩
    cases hs : composable_step b dep [] with
    | inr z =>
      have he := ext_step.Non_comp_step.inj (Sum.inr.inj (by simpa only [dep_step, hs] using hr))
      have ha : a = p := congrArg Prod.fst he
      have hb : b = q := congrArg (fun x => x.2.1) he
      have hz : z = y := congrArg (fun x => x.2.2) he
      subst p
      subst q
      subst y
      exact ⟨[], rest, by simp, by simp, hs⟩
    | inl xs =>
      simp only [dep_step, hs] at hr
      split at hr
      next hf =>
        obtain ⟨pre, suf, he, hp, hq⟩ := ih _ hr
        refine ⟨(a,b)::pre, suf, by simp [he], ?_, hq⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · refine ⟨xs, hs, ?_⟩
          have hn := (_root_.Aux.M15PartA.filter_nil _ _).mp hf
          apply (_root_.Aux.M15PartA.exists_not_every _ _).mpr
          clear hs hf hr ih hp he hq
          induction xs with
          | nil => trivial
          | cons a xs ih =>
            exact ⟨by simpa only [← is_instance_LR_equiv] using hn.1, ih hn.2⟩
        · exact hp z hz
      next => simp at hr

/- HOL4: !dep rest dep'dep p q q' pre suf. wf_pqs dep
  /\ rest = pre ++ [(p,q)] ++ suf
  /\ (!q. MEM q pre ==>
    ?extd. composable_step (SND q) dep [] = INL extd /\
    EVERY ($~ o UNCURRY is_instance_LR) (MAP (λx. (FST q,x)) extd))
  /\ composable_step q dep [] = INR q'
  ==> dep_step dep rest dep'dep = INR $ Non_comp_step (p,q,q') -/
theorem dep_step_complete_non_comp_step :
    ∀ dep rest dep'dep p q q' pre suf, wf_pqs dep ∧ rest = pre ++ [(p, q)] ++ suf ∧ (∀ q, MEM q pre →
        ∃ extd, composable_step (Prod.snd q) dep [] = Sum.inl extd ∧
      EVERY (Not ∘ UNCURRY is_instance_LR) (MAP (fun x => (Prod.fst q, x)) extd)) ∧
    composable_step q dep [] = Sum.inr q' → dep_step dep rest dep'dep = Sum.inr (Non_comp_step (p, q, q')) := by
  rintro dep rest acc p q y pre suf ⟨_, rfl, hp, hs⟩
  induction pre generalizing acc with
  | nil => simp only [List.nil_append, List.cons_append, List.nil_append, dep_step, hs]
  | cons pq pre ih =>
    obtain ⟨xs, hx, hn⟩ := hp pq (by simp)
    have hf : FILTER (Function.uncurry is_instance_LR_compute) (xs.map (fun x => (pq.1,x))) = [] := by
      apply (_root_.Aux.M15PartA.filter_nil _ _).mpr
      simpa only [← is_instance_LR_equiv] using hn
    simpa only [List.cons_append, dep_step, hx, hf, if_pos rfl] using
      ih (acc ++ xs.map (fun x => (pq.1,x))) (fun z hz => hp z (by simp [hz]))

/- HOL4: !dep rest p q q' dep'dep. wf_pqs (dep ++ rest) ==>
  (dep_step dep rest dep'dep = INR $ Non_comp_step (p,q,q'))
  =
  (?pre suf. rest = pre ++ [(p,q)] ++ suf
  /\ (!pq. MEM pq pre ==>
    ?extd. composable_step (SND pq) dep [] = INL extd /\
    ~(EXISTS (λx. is_instance_LR (FST pq) x) extd))
  /\ composable_step q dep [] = INR q') -/
theorem dep_step_eq_non_comp_step :
    ∀ dep rest p q q' dep'dep, wf_pqs (dep ++ rest) →
      (dep_step dep rest dep'dep = Sum.inr (Non_comp_step (p, q, q')) ↔
        ∃ pre suf, rest = pre ++ [(p, q)] ++ suf ∧ (∀ pq, MEM pq pre →
        ∃ extd, composable_step (Prod.snd pq) dep [] = Sum.inl extd ∧
      ¬ EXISTS (fun x => is_instance_LR (Prod.fst pq) x) extd) ∧ composable_step q dep [] = Sum.inr q') := by
  intro dep rest p q y acc hw
  constructor
  · exact fun hs => dep_step_sound_non_comp_step dep rest acc p q y ⟨hw, hs⟩
  · rintro ⟨pre, suf, he, hp, hs⟩
    apply dep_step_complete_non_comp_step dep rest acc p q y pre suf
    refine ⟨((wf_pqs_APPEND _ _).mp hw).1, he, ?_, hs⟩
    intro z hz
    obtain ⟨xs, hx, hn⟩ := hp z hz
    refine ⟨xs, hx, ?_⟩
    have hn' := (_root_.Aux.M15PartA.exists_not_every _ _).mp hn
    clear hx hn hp he hw hs hz
    induction xs with
    | nil => trivial
    | cons a xs ih => exact ⟨hn'.1, ih hn'.2⟩

/- HOL4: !dep dep' dep''. wf_pqs (dep ++ dep') /\ dep_step dep dep' [] = INL dep''
  ==> wf_pqs dep'' -/
theorem dep_step_INL_props :
    ∀ dep dep' dep'', wf_pqs (dep ++ dep') ∧ dep_step dep dep' [] = Sum.inl dep'' → wf_pqs dep'' := by
  exact dep_step_wf_pqs

/- HOL4: !n R x y. NRC R n x y ==> !k. k <= n ==> ?z. NRC R k x z -/
theorem NRC_shorter {α : Type} [Nonempty α] :
    ∀ n (R : α → α → Prop) x y, NRC R n x y → ∀ k, k ≤ n → ∃ z, NRC R k x z := by
  intro n R
  induction n with
  | zero =>
    intro x y h k hk
    have he : k = 0 := by omega
    subst k
    exact ⟨x, rfl⟩
  | succ n ih =>
    rintro x y ⟨z, hxz, hzy⟩ k hk
    cases k with
    | zero => exact ⟨x, rfl⟩
    | succ k =>
      obtain ⟨w, hw⟩ := ih z y hzy k (by omega)
      exact ⟨w, z, hxz, hw⟩

/- HOL4: !R k x y z. (!x y z. R x y /\ R x z ==> y = z)
  /\ NRC R k x y /\ NRC R k x z ==> y = z -/
theorem NRC_inj {α : Type} [Nonempty α] :
    ∀ (R : α → α → Prop) k x y z, (∀ x y z, R x y ∧ R x z → y = z) ∧ NRC R k x y ∧ NRC R k x z → y = z := by
  intro R k
  induction k with
  | zero => rintro x y z ⟨_, rfl, rfl⟩; rfl
  | succ k ih =>
    rintro x y z ⟨hf, ⟨a, ha, hay⟩, ⟨b, hb, hbz⟩⟩
    have he := hf x a b ⟨ha, hb⟩
    subst b
    exact ih a y z ⟨hf, hay, hbz⟩

/- HOL4: !k dep dep' dep'' dep'''.
  NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') k dep' dep''
  /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') k dep' dep'''
  ==> dep'' = dep''' -/
theorem NRC_dep_step_inj :
    ∀ k dep dep' dep'' dep''', NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') k dep' dep'' ∧
      NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') k dep' dep''' → dep'' = dep''' := by
  intro k dep dep' dep'' dep''' h
  apply NRC_inj _ k dep' dep'' dep''' ⟨?_, h⟩
  intro x y z h
  exact Sum.inl.inj (h.1.symm.trans h.2)

/- HOL4: !k dep dep' dep''. wf_pqs (dep ++ dep')
  /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') k dep' dep''
  ==> wf_pqs dep'' -/
theorem NRC_dep_step_wf_pqs :
    ∀ k dep dep' dep'', wf_pqs (dep ++ dep') ∧
      NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') k dep' dep'' → wf_pqs dep'' := by
  intro k dep
  induction k with
  | zero => rintro dep' dep'' ⟨hw, rfl⟩; exact (wf_pqs_APPEND _ _).mp hw |>.2
  | succ k ih =>
    rintro dep' dep'' ⟨hw, z, hz, ht⟩
    have hwz := dep_step_wf_pqs dep dep' z ⟨hw, hz⟩
    exact ih z dep'' ⟨(wf_pqs_APPEND _ _).mpr ⟨(wf_pqs_APPEND _ _).mp hw |>.1, hwz⟩, ht⟩

/- HOL4: !k dep dep'.
  NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') k [] dep'
  ==> NULL dep' -/
theorem NRC_dep_step_NULL :
    ∀ k dep dep', NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') k [] dep' → NULL dep' := by
  intro k dep
  induction k with
  | zero => rintro dep' rfl; trivial
  | succ k ih =>
    rintro dep' ⟨z, hz, ht⟩
    have he : z = [] := (Sum.inl.inj hz).symm
    subst z
    exact ih dep' ht

end holSyntaxCyclicity
namespace Aux.M15PartA
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar holSyntaxCyclicity

theorem advance_paths (dep before after : List (Node × Node)) (n : Nat)
    (hw : wf_pqs dep) (hm : monotone (CURRY (LIST_TO_SET dep))) (hn : 0 < n)
    (hb : wf_pqs before) (hs : dep_step dep before [] = Sum.inl after)
    (hall : ∀ x, wf_pqs [x] → ((∃ y, MEM (x.1,y) before ∧ equiv y x.2) ↔
      has_path_to (CURRY (LIST_TO_SET dep)) n x.1 x.2)) :
    ∀ x, wf_pqs [x] → ((∃ y, MEM (x.1,y) after ∧ equiv y x.2) ↔
      has_path_to (CURRY (LIST_TO_SET dep)) (n+1) x.1 x.2) := by
  have hinv := dep_step_sound_INL dep before after ⟨(wf_pqs_APPEND _ _).mpr ⟨hw,hb⟩,hs⟩
  obtain ⟨_,_,hcomp,pre,hpre,hmem⟩ := hinv
  have hepre : before = pre := by simpa only [List.append_nil] using hpre
  subst pre
  intro x hx
  constructor
  · rintro ⟨y,hy,hey⟩
    obtain ⟨q,res,hq,hqx,hcs,hyr,_⟩ := (hmem (x.1,y)).mp hy
    have hwq := (every_mem _ _).mp hb q hq
    have hpath := (hall q ⟨hwq,trivial⟩).mp ⟨q.2,hq,equiv_refl _ hwq.2⟩
    have hnew := has_path_to_composable_step dep n q.1 q.2 y res ⟨hw,hm,hpath,hcs,hyr⟩
    have hxy : is_const_or_type x.2 := hx.1.2
    rw [hqx] at hnew
    exact has_path_to_equiv _ _ _ _ _ ⟨hxy,hnew,hey⟩
  · intro hp
    obtain ⟨s,z,t,hd,hy,hywt,hpath⟩ := (has_path_to_ind_eq n _ x.1 x.2
      ⟨(wf_dep_wf_pqs dep).mpr hw,hn⟩).mp hp
    have hz := (wf_dep_wf_pqs dep).mpr hw z t hd
    have hsz := LR_TYPE_SUBST_type_preserving z s hz.1
    have hst := LR_TYPE_SUBST_type_preserving t s hz.2
    have hxw := (has_path_to_is_const_or_type _ _ _ _ hpath).1
    obtain ⟨q,hq,a,ha,hqa⟩ := (hall (x.1,LR_TYPE_SUBST s z) ⟨⟨hxw,hsz⟩,trivial⟩).mpr hpath
    let r := MAP (PAIR_MAP (TYPE_SUBST a) I) s ++ a
    have hqr : q = LR_TYPE_SUBST r z := hqa.trans (LR_TYPE_SUBST_compose s a z hz.1)
    obtain ⟨res,hcs,hnot⟩ := hcomp (x.1,q) hq
    obtain ⟨y,hyres,hyend⟩ := composable_INL_MEM dep z t res r
      ⟨hw,hm,hd,by rw [← hqr]; exact hcs⟩
    have hrt := LR_TYPE_SUBST_type_preserving t r hz.2
    have hyw := equiv_is_const_or_type _ y ⟨hrt,hyend⟩
    have he1 : equiv (LR_TYPE_SUBST r t) (LR_TYPE_SUBST s t) :=
      ⟨a,ha,(LR_TYPE_SUBST_compose s a t hz.2).symm⟩
    have he2 := equiv_trans y (LR_TYPE_SUBST r t) (LR_TYPE_SUBST s t)
      ⟨hyw,hrt,hst,hyend,he1⟩
    have he3 := equiv_trans y (LR_TYPE_SUBST s t) x.2
      ⟨hyw,hst,hywt,he2,equiv_symm_imp _ _ ⟨hst,hy⟩⟩
    exact ⟨y,(hmem (x.1,y)).mpr ⟨(x.1,q),res,hq,rfl,hcs,hyres,hnot⟩,he3⟩

end Aux.M15PartA
namespace holSyntaxCyclicity
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar

/- HOL4: !k dep dep'. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ dep_step dep dep [] = INL dep'
    ==> !x. wf_pqs [x]
      ==> (?y. MEM (FST x,y) dep' /\ equiv y (SND x))
        = has_path_to (CURRY $ set dep) 2 (FST x) (SND x) -/
theorem dep_step_has_path_to2 {α : Type} [Nonempty α] :
    ∀ (k : α) dep dep', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧ dep_step dep dep [] = Sum.inl dep' →
      ∀ x, wf_pqs [x] → ((∃ y, MEM (Prod.fst x, y) dep' ∧ equiv y (Prod.snd x)) ↔
        has_path_to (CURRY (LIST_TO_SET dep)) 2 (Prod.fst x) (Prod.snd x)) := by
  rintro _ dep deps ⟨hw,hm,hs⟩
  apply _root_.Aux.M15PartA.advance_paths dep dep deps 1 hw hm (by decide) hw hs
  intro x hx
  constructor
  · rintro ⟨y,hy,he⟩
    have hwy := (_root_.Aux.M15PartA.every_mem _ _).mp hw (x.1,y) hy
    exact (has_path_to_ONE _ _ _ hm).mpr ⟨y,hy,he,hwy.1,hwy.2,hx.1.2⟩
  · intro hp
    obtain ⟨y,hy,he,_,_,_⟩ := (has_path_to_ONE _ _ _ hm).mp hp
    exact ⟨y,hy,he⟩

/- HOL4: !k dep dep'. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') (SUC k) dep dep'
    ==> !x. wf_pqs [x]
      ==> (?y. MEM (FST x,y) dep' /\ equiv y (SND x))
        = has_path_to (CURRY $ set dep) (SUC (SUC k)) (FST x) (SND x) -/
theorem NRC_dep_step_has_path_to :
    ∀ k dep dep', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') (Nat.succ k) dep dep' → ∀ x, wf_pqs [x] →
      ((∃ y, MEM (Prod.fst x, y) dep' ∧ equiv y (Prod.snd x)) ↔
        has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (Nat.succ k)) (Prod.fst x) (Prod.snd x)) := by
  intro k
  induction k with
  | zero =>
    rintro dep deps ⟨hw,hm,mid,hs,he⟩
    change mid = deps at he
    subst mid
    exact dep_step_has_path_to2 () dep deps ⟨hw,hm,hs⟩
  | succ k ih =>
    rintro dep deps ⟨hw,hm,hn⟩
    have he : Nat.succ (Nat.succ k) = (k+1)+1 := rfl
    rw [he] at hn
    obtain ⟨mid,hpre,last,hs,heq⟩ := (_root_.Aux.M15PartA.nrc_split _ (k+1) 1 dep deps).mp hn
    change last = deps at heq
    subst last
    have hmid := NRC_dep_step_wf_pqs (k+1) dep dep mid
      ⟨(wf_pqs_APPEND _ _).mpr ⟨hw,hw⟩,hpre⟩
    exact _root_.Aux.M15PartA.advance_paths dep mid deps (k+2) hw hm (by omega) hmid hs
      (ih dep mid ⟨hw,hm,hpre⟩)

/- HOL4: !k dep dep'. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') (SUC k) dep dep'
  ==> ~(cyclic_len (CURRY $ set dep) $ SUC $ SUC k) -/
theorem NRC_dep_step_NOT_cyclic_len' :
    ∀ k dep dep', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') (Nat.succ k) dep dep' →
      ¬ cyclic_len (CURRY (LIST_TO_SET dep)) (Nat.succ (Nat.succ k)) := by
  rintro k dep res ⟨hw, hm, hn⟩ ⟨x, y, hp, hi⟩
  have hwxy := has_path_to_is_const_or_type _ _ _ _ hp
  obtain ⟨z, hz, ⟨s, hs, he⟩⟩ := (NRC_dep_step_has_path_to k dep res ⟨hw, hm, hn⟩ (x,y)
    (by exact ⟨hwxy, trivial⟩)).mpr hp
  have hwr := NRC_dep_step_wf_pqs (k+1) dep dep res ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hn⟩
  have hwz := (_root_.Aux.M15PartA.every_mem _ _).mp hwr (x,z) hz
  have hiz : is_instance_LR x z := by
    rw [he]
    exact (is_instance_LR_var_renaming2 x y s ⟨hs, hwxy.1, hwxy.2⟩).mpr hi
  obtain ⟨ys, hpre, zs, hstep, heq⟩ :=
    (_root_.Aux.M15PartA.nrc_split _ k 1 dep res).mp hn
  change zs = res at heq
  subst zs
  have hwy := NRC_dep_step_wf_pqs k dep dep ys ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hpre⟩
  obtain ⟨_, _, _, init, _, hmem⟩ := dep_step_sound_INL dep ys res
    ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hwy⟩, hstep⟩
  obtain ⟨q, xs, _, hq, _, hzx, hnot⟩ := (hmem (x,z)).mp hz
  have hnx := (_root_.Aux.M15PartA.every_mem _ _).mp hnot (q.1,z)
    (List.mem_map.mpr ⟨z, hzx, rfl⟩)
  exact hnx (by simpa only [hq] using hiz)

/- HOL4: !k k' dep dep'. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') k dep dep'
  ==> !k'. 1 < k' /\ k' <= SUC k ==> ~(cyclic_len (CURRY $ set dep) k') -/
theorem NRC_dep_step_NOT_cyclic_len {α : Type} [Nonempty α] :
    ∀ k (k' : α) dep dep', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') k dep dep' →
      ∀ (k' : Nat), 1 < k' ∧ k' ≤ Nat.succ k → ¬ cyclic_len (CURRY (LIST_TO_SET dep)) k' := by
  rintro k _ dep dep' ⟨hw, hm, hn⟩ l ⟨hl, hle⟩
  obtain ⟨ys, hy⟩ := NRC_shorter k _ dep dep' hn (l-1) (by omega)
  have he : l-1 = Nat.succ (l-2) := by omega
  rw [he] at hy
  simpa only [show Nat.succ (Nat.succ (l-2)) = l by omega] using
    NRC_dep_step_NOT_cyclic_len' (l-2) dep ys ⟨hw, hm, hy⟩

/- HOL4: !dep deps'. wf_pqs dep /\ monotone (CURRY (set dep))
  /\ dep_step dep dep [] = INL deps'
  ==> composable_len (CURRY (set dep)) 1 -/
theorem dep_step_composable_len1 :
    ∀ dep deps', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧ dep_step dep dep [] = Sum.inl deps' →
      composable_len (CURRY (LIST_TO_SET dep)) 1 := by
  rintro dep res ⟨hw, hm, hr⟩
  apply (composable_len_ONE (α := Unit) (β := Unit) dep ⟨hw, hm⟩).mpr
  rintro q p _ _ ⟨hq, hp⟩
  have hw' : wf_pqs (dep ++ dep ++ []) := by
    simpa using (wf_pqs_APPEND dep dep).mpr ⟨hw, hw⟩
  obtain ⟨xs, hs, _⟩ := dep_step_INL_imp dep dep [] res ⟨hw', hr⟩ q hq
  have hwq := (_root_.Aux.M15PartA.every_mem _ _).mp hw q hq
  exact (_root_.Aux.M15PartA.every_mem _ _).mp
    (composable_step_sound_INL xs q.2 dep ⟨hwq.2, hw, hs⟩).2 p hp

/- HOL4: !k dep dep'. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') (SUC k) dep dep'
  ==> composable_len (CURRY $ set dep) $ SUC k -/
theorem NRC_dep_step_composable_len' :
    ∀ k dep dep', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') (Nat.succ k) dep dep' →
      composable_len (CURRY (LIST_TO_SET dep)) (Nat.succ k) := by
  rintro k dep res ⟨hw, hm, hn⟩
  obtain ⟨ys, hpre, zs, hstep, heq⟩ :=
    (_root_.Aux.M15PartA.nrc_split _ k 1 dep res).mp hn
  change zs = res at heq
  subst zs
  have hwy := NRC_dep_step_wf_pqs k dep dep ys ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hpre⟩
  intro x y p ⟨hp, hpm⟩
  have hwxy := has_path_to_is_const_or_type _ _ _ _ hp
  have hwp := (_root_.Aux.M15PartA.every_mem _ _).mp hw p hpm
  have hx : ∃ z, MEM (x,z) ys ∧ equiv z y := by
    cases k with
    | zero =>
      change dep = ys at hpre
      subst ys
      obtain ⟨z, hz, he, _⟩ := (has_path_to_ONE _ _ _ hm).mp hp
      exact ⟨z, hz, he⟩
    | succ k =>
      exact (NRC_dep_step_has_path_to k dep ys ⟨hw, hm, hpre⟩ (x,y)
        (by exact ⟨hwxy, trivial⟩)).mpr hp
  obtain ⟨z, hz, s, hs, he⟩ := hx
  have hwz := (_root_.Aux.M15PartA.every_mem _ _).mp hwy (x,z) hz
  obtain ⟨xs, hc, _⟩ := dep_step_INL_imp dep ys [] res
    ⟨by simpa using (wf_pqs_APPEND _ _).mpr ⟨hw, hwy⟩, hstep⟩ (x,z) hz
  have hcomp := (_root_.Aux.M15PartA.every_mem _ _).mp
    (composable_step_sound_INL xs z dep ⟨hwz.2, hw, hc⟩).2 p hpm
  rw [he] at hcomp
  exact (composable_var_renaming1 s y p.1 ⟨hwxy.2, hwp.1, hs⟩).mp hcomp

/- HOL4: !k k' dep dep'. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') k dep dep'
  ==> !k'. 0 < k' /\ k' <= k ==> composable_len (CURRY $ set dep) k' -/
theorem NRC_dep_step_composable_len {α : Type} [Nonempty α] :
    ∀ k (k' : α) dep dep', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') k dep dep' →
      ∀ (k' : Nat), 0 < k' ∧ k' ≤ k → composable_len (CURRY (LIST_TO_SET dep)) k' := by
  rintro k _ dep dep' ⟨hw, hm, hn⟩ l ⟨hl, hle⟩
  obtain ⟨ys, hy⟩ := NRC_shorter k _ dep dep' hn l hle
  cases l with
  | zero => omega
  | succ l => exact NRC_dep_step_composable_len' l dep ys ⟨hw, hm, hy⟩

/- HOL4: !k dep dep' x dep''. wf_pqs dep /\ monotone (CURRY (set dep))
  /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') (SUC k) dep dep''
  /\ MEM x dep''
  ==> has_path_to (CURRY $ set dep) (SUC $ SUC k) (FST x) (SND x) -/
theorem NRC_dep_step_has_path_to' {α : Type} [Nonempty α] :
    ∀ k dep (dep' : α) x dep'', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      NRC (fun (dep' : List (Node × Node)) dep'' => dep_step dep dep' [] =
          Sum.inl dep'') (Nat.succ k) dep dep'' ∧ MEM x dep'' →
    has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (Nat.succ k)) (Prod.fst x) (Prod.snd x) := by
  rintro k dep _ x ys ⟨hw, hm, hn, hx⟩
  have hwy := NRC_dep_step_wf_pqs (k+1) dep dep ys ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hn⟩
  have hwx := (_root_.Aux.M15PartA.every_mem _ _).mp hwy x hx
  exact (NRC_dep_step_has_path_to k dep ys ⟨hw, hm, hn⟩ x (by simp [wf_pqs, EVERY, hwx])).mp
    ⟨x.2, hx, equiv_refl x.2 hwx.2⟩

/- HOL4: !dep p q pq'. wf_pqs dep /\ monotone (CURRY (set dep))
  /\ dep_step dep dep [] = INR $ Non_comp_step (p,q,pq')
  ==> has_path_to (CURRY $ set dep) 1 p q /\ MEM pq' dep /\ ~composable q (FST pq') -/
theorem dep_step_non_comp_step_has_path_to1 :
    ∀ dep p q pq', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      dep_step dep dep [] = Sum.inr (Non_comp_step (p, q, pq')) →
      has_path_to (CURRY (LIST_TO_SET dep)) 1 p q ∧ MEM pq' dep ∧ ¬ composable q (Prod.fst pq') := by
  rintro dep p q z ⟨hw, hm, hs⟩
  obtain ⟨pre, suf, he, _, hc⟩ := dep_step_sound_non_comp_step dep dep [] p q z
    ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hs⟩
  have hpq : MEM (p,q) dep := by simp [he]
  have hpqw := (_root_.Aux.M15PartA.every_mem _ _).mp hw (p,q) hpq
  obtain ⟨a, b, hz, hn, _⟩ := composable_step_sound_INR dep z q [] ⟨hpqw.2, hw, hc⟩
  exact ⟨(has_path_to_ONE _ _ _ hm).mpr
    ⟨q, hpq, equiv_refl q hpqw.2, hpqw.1, hpqw.2, hpqw.2⟩, by simp [hz], hn⟩

/- HOL4: !dep p q p' deps'. wf_pqs dep /\ monotone (CURRY (set dep))
  /\ dep_step dep dep deps' = INR $ Cyclic_step (p,q,p')
  ==> has_path_to (CURRY $ set dep) 2 p p' /\ is_instance_LR p p' -/
theorem dep_step_cyclic_step_has_path_to2 :
    ∀ dep p q p' deps', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      dep_step dep dep deps' = Sum.inr (Cyclic_step (p, q, p')) →
      has_path_to (CURRY (LIST_TO_SET dep)) 2 p p' ∧ is_instance_LR p p' := by
  rintro dep p q y acc ⟨hw, hm, hs⟩
  obtain ⟨pre, suf, xs, he, _, hc, hx, hy⟩ := dep_step_sound_cyclic_step dep dep acc p q y
    ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hs⟩
  have hpq : MEM (p,q) dep := by simp [he]
  have hpqw := (_root_.Aux.M15PartA.every_mem _ _).mp hw (p,q) hpq
  have hn := (_root_.Aux.M15PartA.filter_nonempty _ _).mpr hx
  have hyf : MEM y (FILTER (is_instance_LR p) xs) := by
    rw [hy]
    cases hf : FILTER (is_instance_LR p) xs with
    | nil => exact (hn hf).elim
    | cons a rest => simp [HD]
  have hym := (_root_.Aux.M15PartA.mem_filter _ _ _).mp hyf
  exact ⟨has_path_to_composable_step dep 1 p q y xs ⟨hw, hm,
    (has_path_to_ONE _ _ _ hm).mpr
      ⟨q, hpq, equiv_refl q hpqw.2, hpqw.1, hpqw.2, hpqw.2⟩, hc, hym.1⟩, hym.2⟩

/- HOL4: !dep. wf_pqs dep /\ monotone (CURRY (set dep))
  /\ composable_len (CURRY (set dep)) 1
  /\ ~(cyclic_len (CURRY (set dep)) 2)
  ==> ?deps'. dep_step dep dep [] = INL deps' -/
theorem NOT_cyclic_len_composable_len_NRC_dep_step2 :
    ∀ dep, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧ composable_len (CURRY (LIST_TO_SET dep)) 1 ∧
      ¬ cyclic_len (CURRY (LIST_TO_SET dep)) 2 → ∃ deps', dep_step dep dep [] = Sum.inl deps' := by
  rintro dep ⟨hw, hm, hc, hn⟩
  cases hs : dep_step dep dep [] with
  | inl ys => exact ⟨ys, rfl⟩
  | inr e =>
    obtain ⟨_, he⟩ := dep_step_INR_imp dep dep [] e hs
    rcases he.symm with he | he
    · obtain ⟨p,q,y,rfl⟩ := he
      obtain ⟨hp, hi⟩ := dep_step_cyclic_step_has_path_to2 dep p q y [] ⟨hw, hm, hs⟩
      exact (hn ⟨p,y,hp,hi⟩).elim
    · obtain ⟨p,q,z,rfl⟩ := he
      obtain ⟨hp, hz, hnc⟩ := dep_step_non_comp_step_has_path_to1 dep p q z ⟨hw, hm, hs⟩
      exact (hnc (hc p q z ⟨hp,hz⟩)).elim

/- HOL4: !dep dep' p q pq' n. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') (SUC n) dep dep'
  /\ dep_step dep dep' [] = INR $ Non_comp_step (p,q,pq')
  ==> has_path_to (CURRY $ set dep) (SUC $ SUC n) p q /\ MEM pq' dep /\ ~composable q (FST pq') -/
theorem NRC_dep_step_non_comp_step_has_path_to_SUC :
    ∀ dep dep' p q pq' n, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') (Nat.succ n) dep dep' ∧
      dep_step dep dep' [] = Sum.inr (Non_comp_step (p, q, pq')) →
      has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (Nat.succ n)) p q ∧ MEM pq' dep ∧
      ¬ composable q (Prod.fst pq') := by
  rintro dep rest p q z n ⟨hw, hm, hn, hs⟩
  have hwr := NRC_dep_step_wf_pqs (n+1) dep dep rest
    ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hn⟩
  obtain ⟨pre, suf, he, _, hc⟩ := dep_step_sound_non_comp_step dep rest [] p q z
    ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hwr⟩, hs⟩
  have hpq : MEM (p,q) rest := by simp [he]
  have hpqw := (_root_.Aux.M15PartA.every_mem _ _).mp hwr (p,q) hpq
  obtain ⟨a, b, hz, hnc, _⟩ := composable_step_sound_INR dep z q [] ⟨hpqw.2, hw, hc⟩
  exact ⟨NRC_dep_step_has_path_to' n dep () (p,q) rest ⟨hw, hm, hn, hpq⟩,
    by simp [hz], hnc⟩

/- HOL4: !dep dep' deps' p q p' n. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') (SUC n) dep dep'
  /\ dep_step dep dep' deps' = INR $ Cyclic_step (p,q,p')
  ==> has_path_to (CURRY $ set dep) (SUC $ SUC $ SUC n) p p' /\ is_instance_LR p p' -/
theorem NRC_dep_step_cyclic_step_has_path_to_SUC :
    ∀ dep dep' deps' p q p' n, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') (Nat.succ n) dep dep' ∧
      dep_step dep dep' deps' = Sum.inr (Cyclic_step (p, q, p')) →
      has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (Nat.succ (Nat.succ n))) p p' ∧ is_instance_LR p p' := by
  rintro dep rest acc p q y n ⟨hw, hm, hn, hs⟩
  have hwr := NRC_dep_step_wf_pqs (n+1) dep dep rest
    ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hn⟩
  obtain ⟨pre, suf, xs, he, _, hc, hx, hy⟩ := dep_step_sound_cyclic_step dep rest acc p q y
    ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hwr⟩, hs⟩
  have hpq : MEM (p,q) rest := by simp [he]
  have hnf := (_root_.Aux.M15PartA.filter_nonempty _ _).mpr hx
  have hyf : MEM y (FILTER (is_instance_LR p) xs) := by
    rw [hy]
    cases hf : FILTER (is_instance_LR p) xs with
    | nil => exact (hnf hf).elim
    | cons a rest => simp [HD]
  have hym := (_root_.Aux.M15PartA.mem_filter _ _ _).mp hyf
  exact ⟨has_path_to_composable_step dep (n+2) p q y xs ⟨hw, hm,
    NRC_dep_step_has_path_to' n dep () (p,q) rest ⟨hw, hm, hn, hpq⟩, hc, hym.1⟩, hym.2⟩

/- HOL4: !k dep. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ (!k'. 0 < k' /\ k' <= k ==>
  composable_len (CURRY $ set dep) k' /\ ~(cyclic_len (CURRY $ set dep) $ SUC k'))
  ==> ?dep'. NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') k dep dep' -/
theorem NOT_cyclic_len_composable_len_NRC_dep_step :
    ∀ k dep, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧ (∀ k', 0 < k' ∧ k' ≤ k →
        composable_len (CURRY (LIST_TO_SET dep)) k' ∧ ¬ cyclic_len (CURRY (LIST_TO_SET dep)) (Nat.succ k')) →
    ∃ dep', NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') k dep dep' := by
  intro k
  induction k with
  | zero => rintro dep _; exact ⟨dep, rfl⟩
  | succ k ih =>
    rintro dep ⟨hw, hm, hall⟩
    obtain ⟨ys, hn⟩ := ih dep ⟨hw, hm, fun j hj => hall j ⟨hj.1, by omega⟩⟩
    obtain ⟨hc, hnc⟩ := hall (k+1) ⟨by omega, by omega⟩
    have hs : ∃ zs, dep_step dep ys [] = Sum.inl zs := by
      cases hstep : dep_step dep ys [] with
      | inl zs => exact ⟨zs, rfl⟩
      | inr e =>
        obtain ⟨_, he⟩ := dep_step_INR_imp dep ys [] e hstep
        rcases he.symm with he | he
        · obtain ⟨p,q,y,rfl⟩ := he
          have hp : has_path_to (CURRY (LIST_TO_SET dep)) (k+2) p y ∧ is_instance_LR p y := by
            cases k with
            | zero =>
              change dep = ys at hn
              subst ys
              exact dep_step_cyclic_step_has_path_to2 dep p q y [] ⟨hw, hm, hstep⟩
            | succ n => exact NRC_dep_step_cyclic_step_has_path_to_SUC dep ys [] p q y n ⟨hw, hm, hn, hstep⟩
          exact (hnc ⟨p,y,hp⟩).elim
        · obtain ⟨p,q,z,rfl⟩ := he
          have hp : has_path_to (CURRY (LIST_TO_SET dep)) (k+1) p q ∧ MEM z dep ∧ ¬ composable q z.1 := by
            cases k with
            | zero =>
              change dep = ys at hn
              subst ys
              exact dep_step_non_comp_step_has_path_to1 dep p q z ⟨hw, hm, hstep⟩
            | succ n => exact NRC_dep_step_non_comp_step_has_path_to_SUC dep ys p q z n ⟨hw, hm, hn, hstep⟩
          exact (hp.2.2 (hc p q z ⟨hp.1,hp.2.1⟩)).elim
    obtain ⟨zs, hs⟩ := hs
    exact ⟨zs, (_root_.Aux.M15PartA.nrc_split _ k 1 dep zs).mpr ⟨ys, hn, zs, hs, rfl⟩⟩

/- HOL4: !k k' dep. wf_pqs dep /\ monotone (CURRY $ set dep)
  ==>
  (?dep'. NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') k dep dep')
  = (!k'. 0 < k' /\ k' <= k ==>
  composable_len (CURRY $ set dep) k' /\ ~(cyclic_len (CURRY $ set dep) $ SUC k')) -/
theorem NRC_dep_step_NOT_cyclic_len_composable_len_eq {α : Type} [Nonempty α] :
    ∀ k (k' : α) dep, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) →
      ((∃ dep', NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') k dep dep') ↔
        ∀ (k' : Nat), 0 < k' ∧ k' ≤ k →
      composable_len (CURRY (LIST_TO_SET dep)) k' ∧ ¬ cyclic_len (CURRY (LIST_TO_SET dep)) (Nat.succ k')) := by
  rintro k _ dep ⟨hw, hm⟩
  constructor
  · rintro ⟨ys, hy⟩ l ⟨hl, hle⟩
    exact ⟨NRC_dep_step_composable_len k () dep ys ⟨hw, hm, hy⟩ l ⟨hl, hle⟩,
      NRC_dep_step_NOT_cyclic_len k () dep ys ⟨hw, hm, hy⟩ (l+1) ⟨by omega, by omega⟩⟩
  · exact fun h => NOT_cyclic_len_composable_len_NRC_dep_step k dep ⟨hw, hm, h⟩

/- HOL4: !n n' dep deps deps' deps''.
  NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') n deps deps'
  /\ ~NULL deps'
  /\ n' < n
  /\ NRC (λdep' dep''. dep_step dep dep' [] = INL dep'') n' deps deps''
  ==> ~NULL deps'' -/
theorem NRC_dep_step_NULL' :
    ∀ n n' dep deps deps' deps'', NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') n deps deps' ∧
      ¬ NULL deps' ∧ n' < n ∧ NRC (fun dep' dep'' => dep_step dep dep' [] = Sum.inl dep'') n' deps deps'' →
      ¬ NULL deps'' := by
  rintro n m dep xs ys zs ⟨hn, hy, hm, hz⟩ hnull
  have he : n = m+(n-m) := by omega
  rw [he] at hn
  obtain ⟨w, hw, ht⟩ := (_root_.Aux.M15PartA.nrc_split _ m (n-m) xs ys).mp hn
  have hwz := NRC_dep_step_inj m dep xs w zs ⟨hw, hz⟩
  have hempty : zs = [] := by
    cases zs with
    | nil => rfl
    | cons a zs => exact False.elim hnull
  rw [hwz, hempty] at ht
  exact hy (NRC_dep_step_NULL (n-m) dep ys ht)

end holSyntaxCyclicity
namespace Aux.M15PartA
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar holSyntaxCyclicity

theorem advance_steps_inv (dep xs ys zs : List (Node × Node)) (k j : Nat)
    (hi : dep_steps_inv dep k xs (j+1) ys) (hne : ys ≠ [])
    (hs : dep_step dep ys [] = Sum.inl zs) : dep_steps_inv dep k xs j zs := by
  have hw : wf_pqs (dep ++ xs) ∧ wf_pqs ys := (wf_pqs_APPEND _ _).mp hi.1
  have hwd : wf_pqs dep := ((wf_pqs_APPEND _ _).mp hw.1).1
  have hwz := dep_step_wf_pqs dep ys zs ⟨(wf_pqs_APPEND _ _).mpr ⟨hwd, hw.2⟩, hs⟩
  refine ⟨(wf_pqs_APPEND _ _).mpr ⟨hw.1, hwz⟩, by have := hi.2.1; omega, ?_, ?_⟩
  · have he : k-j = (k-(j+1))+1 := by have := hi.2.1; omega
    rw [he]
    exact (nrc_split _ _ _ _ _).mpr ⟨ys, hi.2.2.1, zs, hs, rfl⟩
  · rintro ws ⟨_, hn⟩
    have he : k-j-1 = k-(j+1) := by omega
    rw [he] at hn
    have eq := NRC_dep_step_inj (k-(j+1)) dep xs ys ws ⟨hi.2.2.1, hn⟩
    exact eq ▸ hne

end Aux.M15PartA
namespace holSyntaxCyclicity
open HOL mlstring misc overloading_holSyntax overloading_holSyntaxExtra holSyntaxRenamingTyvar

/- HOL4: !k k' dep i j. wf_pqs dep /\ monotone (CURRY $ set dep) /\ ~NULL dep /\ j <= i
  ==>
  (?dep'. dep_steps_inv dep i dep j dep')
  = (
    (1 < i - j ==> ?x y. has_path_to (CURRY $ set dep) (i - j) x y )
    /\ !k'. 0 < k' /\ k' <= i - j ==>
    composable_len (CURRY $ set dep) k' /\ ~(cyclic_len (CURRY $ set dep) $ SUC k')) -/
theorem dep_steps_inv_eq' {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (k : α) (k' : β) dep i j, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧ ¬ NULL dep ∧ j ≤ i →
      ((∃ dep', dep_steps_inv dep i dep j dep') ↔
        (1 < i - j → ∃ x y, has_path_to (CURRY (LIST_TO_SET dep)) (i - j) x y) ∧ ∀ (k' : Nat), 0 < k' ∧
      k' ≤ i - j →
      composable_len (CURRY (LIST_TO_SET dep)) k' ∧ ¬ cyclic_len (CURRY (LIST_TO_SET dep)) (Nat.succ k')) := by
  rintro _ _ dep i j ⟨hw, hm, hd, hji⟩
  constructor
  · rintro ⟨ys, hi⟩
    refine ⟨?_, (NRC_dep_step_NOT_cyclic_len_composable_len_eq (i-j) () dep ⟨hw, hm⟩).mp
      ⟨ys, hi.2.2.1⟩⟩
    intro hn
    obtain ⟨zs, hz⟩ := NRC_shorter (i-j) _ dep ys hi.2.2.1 (i-j-1) (by omega)
    have hne := hi.2.2.2 zs ⟨by omega, hz⟩
    cases zs with
    | nil => exact (hne rfl).elim
    | cons pq zs =>
      have he : i-j-1 = Nat.succ (i-j-2) := by omega
      rw [he] at hz
      refine ⟨pq.1, pq.2, ?_⟩
      have hp := NRC_dep_step_has_path_to' (i-j-2) dep () pq (pq::zs)
        ⟨hw, hm, hz, by simp⟩
      simpa only [show Nat.succ (Nat.succ (i-j-2)) = i-j by omega] using hp
  · rintro ⟨hp, hall⟩
    obtain ⟨ys, hn⟩ := (NRC_dep_step_NOT_cyclic_len_composable_len_eq (i-j) () dep ⟨hw, hm⟩).mpr hall
    have hwy := NRC_dep_step_wf_pqs (i-j) dep dep ys ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hn⟩
    refine ⟨ys, (wf_pqs_APPEND _ _).mpr ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hwy⟩,
      hji, hn, ?_⟩
    rintro zs ⟨hnpos, hz⟩ hze
    by_cases hlt : 1 < i-j
    · obtain ⟨x,y,hpath⟩ := hp hlt
      have he : i-j-1 = Nat.succ (i-j-2) := by omega
      rw [he] at hz
      have hlen : i-j = Nat.succ (Nat.succ (i-j-2)) := by omega
      rw [hlen] at hpath
      have hwxy := has_path_to_is_const_or_type _ _ _ _ hpath
      obtain ⟨z, hmz, _⟩ := (NRC_dep_step_has_path_to (i-j-2) dep zs ⟨hw, hm, hz⟩ (x,y)
        (by exact ⟨hwxy, trivial⟩)).mpr hpath
      simpa only [hze, List.not_mem_nil] using hmz
    · have he : i-j-1 = 0 := by omega
      rw [he] at hz
      change dep = zs at hz
      exact hd (by simp [hz, hze, NULL])

/- HOL4: !k k' dep dep'. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ dep_steps_inv dep k dep k' dep'
    ==> !x. wf_pqs [x]
      ==> (?y. MEM (FST x,y) dep' /\ equiv y (SND x))
        = has_path_to (CURRY $ set dep) (SUC $ k - k') (FST x) (SND x) -/
theorem dep_steps_inv_has_path_to :
    ∀ k k' dep dep', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧ dep_steps_inv dep k dep k' dep' →
      ∀ x, wf_pqs [x] → ((∃ y, MEM (Prod.fst x, y) dep' ∧ equiv y (Prod.snd x)) ↔
        has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (k - k')) (Prod.fst x) (Prod.snd x)) := by
  rintro k j dep ys ⟨hw, hm, hi⟩ x hx
  cases he : k-j with
  | zero =>
    have hy := hi.2.2.1
    rw [he] at hy
    change dep = ys at hy
    subst ys
    rw [has_path_to_ONE _ _ _ hm]
    constructor
    · rintro ⟨y, hy, heq⟩
      have hwy := (_root_.Aux.M15PartA.every_mem _ _).mp hw (x.1,y) hy
      exact ⟨y, hy, heq, hx.1.1, hwy.2, hx.1.2⟩
    · rintro ⟨y, hy, heq, _⟩
      exact ⟨y, hy, heq⟩
  | succ n =>
    exact NRC_dep_step_has_path_to n dep ys ⟨hw, hm, by simpa only [he] using hi.2.2.1⟩ x hx

/- HOL4: !dep k deps x. wf_pqs dep /\ wf_pqs deps
    /\ dep_steps dep (SUC k) deps = x
    /\ (?p q q'. x = Cyclic_step (p,q,q') \/ ?p q q'. x = Non_comp_step (p,q,q'))
    ==> ?n deps'. dep_steps_inv dep k deps n deps'
    /\ dep_step dep deps' [] = INR x -/
theorem dep_steps_sound_cyclic_step_non_comp_step :
    ∀ dep k deps x, wf_pqs dep ∧ wf_pqs deps ∧ dep_steps dep (Nat.succ k) deps = x ∧
      (∃ p q q', x = Cyclic_step (p, q, q') ∨ ∃ p q q', x = Non_comp_step (p, q, q')) →
      ∃ n deps', dep_steps_inv dep k deps n deps' ∧ dep_step dep deps' [] = Sum.inr x := by
  rintro dep k xs x ⟨hw, hws, hr, hx⟩
  have hxa : ∀ j, x ≠ Acyclic j := by
    rintro j he
    rcases hx with ⟨p,q,y,hc | ⟨p',q',y',hc⟩⟩ <;> simp_all
  have hxm : x ≠ Maybe_cyclic := by
    intro he
    rcases hx with ⟨p,q,y,hc | ⟨p',q',y',hc⟩⟩ <;> simp_all
  have aux : ∀ j ys, dep_steps_inv dep k xs j ys →
      dep_steps dep (j+1) ys = x →
      ∃ n zs, dep_steps_inv dep k xs n zs ∧ dep_step dep zs [] = Sum.inr x := by
    intro j
    induction j with
    | zero =>
      intro ys hi hr
      cases ys with
      | nil => exact (hxa 1 hr.symm).elim
      | cons a ys =>
        cases hs : dep_step dep (a::ys) [] with
        | inr e =>
          have he : e = x := by simpa only [dep_steps, hs] using hr
          exact ⟨0, a::ys, hi, he ▸ hs⟩
        | inl zs =>
          have hh : dep_steps dep 0 zs = x := by simpa only [dep_steps, hs] using hr
          cases zs with
          | nil => exact (hxa 0 hh.symm).elim
          | cons => exact (hxm hh.symm).elim
    | succ j ih =>
      intro ys hi hr
      cases ys with
      | nil => exact (hxa (j+2) hr.symm).elim
      | cons a ys =>
        cases hs : dep_step dep (a::ys) [] with
        | inr e =>
          have he : e = x := by simpa only [dep_steps, hs] using hr
          exact ⟨j+1, a::ys, hi, he ▸ hs⟩
        | inl zs =>
          exact ih zs (_root_.Aux.M15PartA.advance_steps_inv dep xs (a::ys) zs k j hi (by simp) hs)
            (by simpa only [dep_steps, hs] using hr)
  apply aux k xs ?_ hr
  refine ⟨(wf_pqs_APPEND _ _).mpr ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hws⟩, hws⟩,
    Nat.le_refl _, ?_, ?_⟩
  · rw [Nat.sub_self]; rfl
  · intro zs hh; omega

/- HOL4: !dep k deps deps' n x. wf_pqs dep
    /\ dep_steps_inv dep k deps n deps'
    /\ dep_step dep deps' [] = INR x
    /\ (?p q q'. x = Cyclic_step (p,q,q') \/ ?p q pq'. x = Non_comp_step (p,q,pq'))
    ==> dep_steps dep (SUC k) deps = x -/
theorem dep_steps_complete_cyclic_step_non_comp_step :
    ∀ dep k deps deps' n x, wf_pqs dep ∧ dep_steps_inv dep k deps n deps' ∧
      dep_step dep deps' [] = Sum.inr x ∧ (∃ p q q', x = Cyclic_step (p, q, q') ∨
        ∃ p q pq', x = Non_comp_step (p, q, pq')) → dep_steps dep (Nat.succ k) deps = x := by
  rintro dep k xs ys n x ⟨hw, hi, hs, hx⟩
  have aux : ∀ m xs, NRC (fun a b => dep_step dep a [] = Sum.inl b) m xs ys →
      ∀ j, dep_steps dep (m+j+1) xs = x := by
    intro m
    induction m with
    | zero =>
      intro xs hn j
      change xs = ys at hn
      subst xs
      cases ys with
      | nil => simp [dep_step] at hs
      | cons y ys => simp [dep_steps, hs, Nat.add_assoc]
    | succ m ih =>
      rintro xs ⟨zs, hz, ht⟩ j
      cases xs with
      | nil =>
        have he : zs = [] := (Sum.inl.inj hz).symm
        subst zs
        have hem : ys = [] := by
          have hh := NRC_dep_step_NULL m dep ys ht
          cases ys with
          | nil => rfl
          | cons => exact False.elim hh
        subst ys
        simp [dep_step] at hs
      | cons y xs => simpa [dep_steps, hz, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih zs ht j
  have hh := aux (k-n) xs hi.2.2.1 n
  simpa only [Nat.sub_add_cancel hi.2.1] using hh

/- HOL4: !dep deps k x. wf_pqs dep
    /\ (?p q q'. x = Cyclic_step (p,q,q') \/ ?p q pq'. x = Non_comp_step (p,q,pq'))
    ==> (dep_steps dep (SUC k) dep = x
    <=> ?n deps. dep_steps_inv dep k dep n deps
    /\ dep_step dep deps [] = INR x) -/
theorem dep_steps_eq_cyclic_step_non_comp_step {α : Type} [Nonempty α] :
    ∀ dep (deps : α) k x, wf_pqs dep ∧ (∃ p q q', x = Cyclic_step (p, q, q') ∨
        ∃ p q pq', x = Non_comp_step (p, q, pq')) → (dep_steps dep (Nat.succ k) dep = x ↔
      ∃ n deps, dep_steps_inv dep k dep n deps ∧ dep_step dep deps [] = Sum.inr x) := by
  rintro dep deps k x ⟨hw, hx⟩
  constructor
  · intro h
    exact dep_steps_sound_cyclic_step_non_comp_step dep k dep x ⟨hw, hw, h, hx⟩
  · rintro ⟨n, ys, hi, hs⟩
    exact dep_steps_complete_cyclic_step_non_comp_step dep k dep ys n x ⟨hw, hi, hs, hx⟩

/- HOL4: !k dep p q p'.
  wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ dep_steps dep (SUC k) dep = Cyclic_step (p,q,p')
  ==> ?n. n <= k /\ has_path_to (CURRY (set dep)) (SUC $ SUC n) p p'
    /\ is_instance_LR p p'
    /\ !k. 0 < k /\ k <= n ==>
      composable_len (CURRY $ set dep) k
      /\ ~(cyclic_len (CURRY $ set dep) $ SUC k) -/
theorem dep_steps_sound_cyclic_step_len :
    ∀ k dep p q p', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      dep_steps dep (Nat.succ k) dep = Cyclic_step (p, q, p') →
      ∃ n, n ≤ k ∧ has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (Nat.succ n)) p p' ∧ is_instance_LR p p' ∧
      ∀ k, 0 < k ∧ k ≤ n →
      composable_len (CURRY (LIST_TO_SET dep)) k ∧ ¬ cyclic_len (CURRY (LIST_TO_SET dep)) (Nat.succ k) := by
  rintro k dep p q y ⟨hw, hm, hs⟩
  obtain ⟨j, ys, hi, ht⟩ := dep_steps_sound_cyclic_step_non_comp_step dep k dep (Cyclic_step (p,q,y))
    ⟨hw, hw, hs, p, q, y, Or.inl rfl⟩
  refine ⟨k-j, by omega, ?_, ?_⟩
  · cases he : k-j with
    | zero =>
      have hn := hi.2.2.1
      rw [he] at hn
      change dep = ys at hn
      subst ys
      exact (dep_step_cyclic_step_has_path_to2 dep p q y [] ⟨hw, hm, ht⟩).1
    | succ n =>
      have hn := hi.2.2.1
      rw [he] at hn
      exact (NRC_dep_step_cyclic_step_has_path_to_SUC dep ys [] p q y n ⟨hw, hm, hn, ht⟩).1
  · refine ⟨?_, ?_⟩
    · obtain ⟨_, _, xs, _, _, _, hx, hy⟩ := dep_step_sound_cyclic_step dep ys [] p q y
        ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, ((wf_pqs_APPEND _ _).mp hi.1).2⟩, ht⟩
      have hf : MEM y (FILTER (is_instance_LR p) xs) := by
        rw [hy]
        have hn := (_root_.Aux.M15PartA.filter_nonempty _ _).mpr hx
        cases hh : FILTER (is_instance_LR p) xs with
        | nil => exact (hn hh).elim
        | cons => simp [HD]
      exact ((_root_.Aux.M15PartA.mem_filter _ _ _).mp hf).2
    · exact (NRC_dep_step_NOT_cyclic_len_composable_len_eq (k-j) () dep ⟨hw, hm⟩).mp ⟨ys, hi.2.2.1⟩

/- HOL4: !k dep p q p'.
  wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ dep_steps dep (SUC k) dep = Cyclic_step (p,q,p')
  ==> ?n. n <= k /\ has_path_to (CURRY (set dep)) (SUC $ SUC n) p p'
    /\ is_instance_LR p p' -/
theorem dep_steps_sound_cyclic_step_len' :
    ∀ k dep p q p', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      dep_steps dep (Nat.succ k) dep = Cyclic_step (p, q, p') →
      ∃ n, n ≤ k ∧ has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (Nat.succ n)) p p' ∧ is_instance_LR p p' := by
  intro k dep p q p' h
  obtain ⟨n, hn, hp, hi, _⟩ := dep_steps_sound_cyclic_step_len k dep p q p' h
  exact ⟨n, hn, hp, hi⟩

/- HOL4: !k dep p q pq'.
  wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ dep_steps dep (SUC k) dep = Non_comp_step (p,q,pq')
  ==> ?n. n <= k
    /\ has_path_to (CURRY $ set dep) (SUC n) p q /\ MEM pq' dep
    /\ ~composable q (FST pq')
    /\ !k. 0 < k /\ k <= n ==>
      composable_len (CURRY $ set dep) k
      /\ ~(cyclic_len (CURRY $ set dep) $ SUC k) -/
theorem dep_steps_sound_non_comp_step_len :
    ∀ k dep p q pq', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      dep_steps dep (Nat.succ k) dep = Non_comp_step (p, q, pq') →
      ∃ n, n ≤ k ∧ has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ n) p q ∧ MEM pq' dep ∧
      ¬ composable q (Prod.fst pq') ∧ ∀ k, 0 < k ∧ k ≤ n →
      composable_len (CURRY (LIST_TO_SET dep)) k ∧ ¬ cyclic_len (CURRY (LIST_TO_SET dep)) (Nat.succ k) := by
  rintro k dep p q z ⟨hw, hm, hs⟩
  obtain ⟨j, ys, hi, ht⟩ := dep_steps_sound_cyclic_step_non_comp_step dep k dep (Non_comp_step (p,q,z))
    ⟨hw, hw, hs, p, q, q, Or.inr ⟨p, q, z, rfl⟩⟩
  have hp : has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (k-j)) p q ∧
      MEM z dep ∧ ¬ composable q z.1 := by
    cases he : k-j with
    | zero =>
      have hn := hi.2.2.1
      rw [he] at hn
      change dep = ys at hn
      subst ys
      exact dep_step_non_comp_step_has_path_to1 dep p q z ⟨hw, hm, ht⟩
    | succ n =>
      have hn := hi.2.2.1
      rw [he] at hn
      exact NRC_dep_step_non_comp_step_has_path_to_SUC dep ys p q z n ⟨hw, hm, hn, ht⟩
  exact ⟨k-j, by omega, hp.1, hp.2.1, hp.2.2,
    (NRC_dep_step_NOT_cyclic_len_composable_len_eq (k-j) () dep ⟨hw, hm⟩).mp ⟨ys, hi.2.2.1⟩⟩

/- HOL4: !k dep p q pq'.
  wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ dep_steps dep (SUC k) dep = Non_comp_step (p,q,pq')
  ==> ?n. n <= k
    /\ has_path_to (CURRY $ set dep) (SUC n) p q /\ MEM pq' dep
    /\ ~composable q (FST pq') -/
theorem dep_steps_sound_non_comp_step_len' :
    ∀ k dep p q pq', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      dep_steps dep (Nat.succ k) dep = Non_comp_step (p, q, pq') →
      ∃ n, n ≤ k ∧ has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ n) p q ∧ MEM pq' dep ∧
      ¬ composable q (Prod.fst pq') := by
  intro k dep p q pq' h
  obtain ⟨n, hn, hp, hm, hc, _⟩ := dep_steps_sound_non_comp_step_len k dep p q pq' h
  exact ⟨n, hn, hp, hm, hc⟩

/- HOL4: !dep k' deps' deps k.
    dep_steps_inv dep k deps k' deps'
    /\ dep_steps dep k' deps' = Maybe_cyclic
    ==> ?deps'. dep_steps_inv dep k deps 0 deps' /\ ~NULL deps' -/
theorem dep_steps_sound_maybe_cyclic' :
    ∀ dep k' deps' deps k, dep_steps_inv dep k deps k' deps' ∧ dep_steps dep k' deps' = Maybe_cyclic →
      ∃ deps', dep_steps_inv dep k deps 0 deps' ∧ ¬ NULL deps' := by
  intro dep j
  induction j with
  | zero =>
    rintro ys xs k ⟨hi, hr⟩
    cases ys with
    | nil => simp [dep_steps] at hr
    | cons a ys => exact ⟨a::ys, hi, by simp [NULL]⟩
  | succ j ih =>
    rintro ys xs k ⟨hi, hr⟩
    cases ys with
    | nil => simp [dep_steps] at hr
    | cons a ys =>
      cases hs : dep_step dep (a::ys) [] with
      | inl zs =>
        have hi' := _root_.Aux.M15PartA.advance_steps_inv dep xs (a::ys) zs k j hi (by simp) hs
        exact ih zs xs k ⟨hi', by simpa only [dep_steps, hs] using hr⟩
      | inr e =>
        have he : e = Maybe_cyclic := by simpa only [dep_steps, hs] using hr
        exact (dep_step_INR.2 dep (a::ys) [] (he ▸ hs)).elim

/- HOL4: !dep k. wf_pqs dep
    /\ dep_steps dep k dep = Maybe_cyclic
    ==> ?deps'. dep_steps_inv dep k dep 0 deps' /\ ~NULL deps' -/
theorem dep_steps_sound_maybe_cyclic :
    ∀ dep k, wf_pqs dep ∧ dep_steps dep k dep = Maybe_cyclic →
      ∃ deps', dep_steps_inv dep k dep 0 deps' ∧ ¬ NULL deps' := by
  rintro dep k ⟨hw, hr⟩
  apply dep_steps_sound_maybe_cyclic' dep k dep dep k ⟨?_, hr⟩
  refine ⟨?_, Nat.le_refl _, ?_, ?_⟩
  · exact (wf_pqs_APPEND _ _).mpr ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hw⟩
  · rw [Nat.sub_self]; rfl
  · intro zs h; omega

/- HOL4: !dep k. wf_pqs dep
    /\ dep_steps dep k dep = Maybe_cyclic
    /\ monotone $ CURRY $ set dep
    ==> (!l. 0 < l /\ l <= k ==>
      composable_len (CURRY $ set dep) l
      /\ ~(cyclic_len (CURRY $ set dep) $ SUC l))
    /\ ?x y. has_path_to (CURRY $ set dep) (SUC k) x y -/
theorem dep_steps_sound_maybe_cyclic_len :
    ∀ dep k, wf_pqs dep ∧ dep_steps dep k dep = Maybe_cyclic ∧ monotone (CURRY (LIST_TO_SET dep)) →
      (∀ l, 0 < l ∧ l ≤ k →
        composable_len (CURRY (LIST_TO_SET dep)) l ∧ ¬ cyclic_len (CURRY (LIST_TO_SET dep)) (Nat.succ l)) ∧
    ∃ x y, has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ k) x y := by
  rintro dep k ⟨hw, hr, hm⟩
  obtain ⟨ys, hi, hn⟩ := dep_steps_sound_maybe_cyclic dep k ⟨hw, hr⟩
  have hnr : NRC (fun a b => dep_step dep a [] = Sum.inl b) k dep ys := by
    simpa only [Nat.sub_zero] using hi.2.2.1
  refine ⟨?_, ?_⟩
  · exact (NRC_dep_step_NOT_cyclic_len_composable_len_eq k () dep ⟨hw, hm⟩).mp ⟨ys, hnr⟩
  · cases ys with
    | nil => exact (hn True.intro).elim
    | cons pq ys =>
      have hwy : wf_pqs (pq::ys) := ((wf_pqs_APPEND _ _).mp hi.1).2
      refine ⟨pq.1, pq.2, ?_⟩
      have hp := (dep_steps_inv_has_path_to k 0 dep (pq::ys) ⟨hw, hm, hi⟩ pq
        (by exact ⟨hwy.1, trivial⟩)).mp
          ⟨pq.2, by simp, equiv_refl pq.2 hwy.1.2⟩
      simpa only [Nat.sub_zero] using hp

/- HOL4: !dep k deps deps'.
    dep_steps_inv dep k deps 0 deps' /\ ~NULL deps'
    ==> dep_steps dep k deps = Maybe_cyclic -/
theorem dep_steps_complete_maybe_cyclic' :
    ∀ dep k deps deps', dep_steps_inv dep k deps 0 deps' ∧ ¬ NULL deps' → dep_steps dep k deps = Maybe_cyclic := by
  rintro dep k xs ys ⟨hi, hy⟩
  have hn := hi.2.2.1
  simp only [Nat.sub_zero] at hn
  clear hi
  induction k generalizing xs with
  | zero =>
    change xs = ys at hn
    subst xs
    cases ys with
    | nil => exact (hy True.intro).elim
    | cons => rfl
  | succ k ih =>
    obtain ⟨zs, hz, ht⟩ := hn
    cases xs with
    | nil =>
      have he : zs = [] := (Sum.inl.inj hz).symm
      subst zs
      exact (hy (NRC_dep_step_NULL k dep ys ht)).elim
    | cons x xs =>
      simp only [dep_steps, hz]
      exact ih zs ht

/- HOL4: !dep k deps deps'.
    dep_steps_inv dep k dep 0 deps' /\ ~NULL deps'
    ==> dep_steps dep k dep = Maybe_cyclic -/
theorem dep_steps_complete_maybe_cyclic {α : Type} [Nonempty α] :
    ∀ dep k (deps : α) deps', dep_steps_inv dep k dep 0 deps' ∧ ¬ NULL deps' →
      dep_steps dep k dep = Maybe_cyclic := by
  intro dep k deps deps' h
  exact dep_steps_complete_maybe_cyclic' dep k dep deps' h

/- HOL4: !dep k deps. wf_pqs dep ==>
    (dep_steps dep k dep = Maybe_cyclic
      <=> ?deps'. dep_steps_inv dep k dep 0 deps' /\ ~NULL deps') -/
theorem dep_steps_eq_maybe_cyclic {α : Type} [Nonempty α] :
    ∀ dep k (deps : α), wf_pqs dep → (dep_steps dep k dep = Maybe_cyclic ↔
        ∃ deps', dep_steps_inv dep k dep 0 deps' ∧ ¬ NULL deps') := by
  intro dep k deps hw
  constructor
  · exact fun h => dep_steps_sound_maybe_cyclic dep k ⟨hw, h⟩
  · rintro ⟨ys, hi⟩
    exact dep_steps_complete_maybe_cyclic' dep k dep ys hi

/- HOL4: !dep k x y.
    wf_pqs dep
    /\ monotone $ CURRY $ set dep
    /\ (!l. 0 < l /\ l <= k ==>
      composable_len (CURRY $ set dep) l
      /\ ~(cyclic_len (CURRY $ set dep) $ SUC l))
    /\ has_path_to (CURRY $ set dep) (SUC k) x y
    ==> dep_steps dep k dep = Maybe_cyclic -/
theorem dep_steps_complete_maybe_cyclic_len :
    ∀ dep k x y, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧ (∀ l, 0 < l ∧ l ≤ k →
        composable_len (CURRY (LIST_TO_SET dep)) l ∧ ¬ cyclic_len (CURRY (LIST_TO_SET dep)) (Nat.succ l)) ∧
    has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ k) x y → dep_steps dep k dep = Maybe_cyclic := by
  rintro dep k x y ⟨hw, hm, hl, hp⟩
  obtain ⟨ys, hn⟩ := NOT_cyclic_len_composable_len_NRC_dep_step k dep ⟨hw, hm, hl⟩
  have hwy := NRC_dep_step_wf_pqs k dep dep ys ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hn⟩
  have hne : ¬ NULL ys := by
    cases k with
    | zero =>
      change dep = ys at hn
      subst ys
      obtain ⟨z, hz, _⟩ := (has_path_to_ONE _ x y hm).mp hp
      intro hh
      have hd : dep = [] := by cases dep <;> simp_all [NULL]
      simpa only [hd, CURRY, LIST_TO_SET, List.not_mem_nil] using hz
    | succ n =>
      have hxy := has_path_to_is_const_or_type _ _ x y hp
      obtain ⟨z, hz, _⟩ := (NRC_dep_step_has_path_to n dep ys ⟨hw, hm, hn⟩ (x,y)
        (by exact ⟨hxy, trivial⟩)).mpr hp
      intro hh
      have he : ys = [] := by cases ys <;> simp_all [NULL]
      simpa only [he, List.not_mem_nil] using hz
  apply dep_steps_complete_maybe_cyclic' dep k dep ys
  refine ⟨⟨(wf_pqs_APPEND _ _).mpr ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hwy⟩,
    by omega, by simpa using hn, ?_⟩, hne⟩
  rintro zs ⟨hk, hz⟩ he
  have hnot := NRC_dep_step_NULL' k (k-1) dep dep ys zs ⟨hn, hne, by omega, by simpa using hz⟩
  exact hnot (by simp [he, NULL])

/- HOL4: !dep k deps deps'.
    wf_pqs dep /\ monotone $ CURRY $ set dep
    ==>
    (dep_steps dep k dep = Maybe_cyclic
    <=>
    (!l. 0 < l /\ l <= k ==>
      composable_len (CURRY $ set dep) l
      /\ ~(cyclic_len (CURRY $ set dep) $ SUC l))
    /\ ?x y. has_path_to (CURRY $ set dep) (SUC k) x y) -/
theorem dep_steps_eq_maybe_cyclic_len {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ dep k (deps : α) (deps' : β), wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) →
      (dep_steps dep k dep = Maybe_cyclic ↔ (∀ l, 0 < l ∧ l ≤ k →
          composable_len (CURRY (LIST_TO_SET dep)) l ∧ ¬ cyclic_len (CURRY (LIST_TO_SET dep)) (Nat.succ l)) ∧
    ∃ x y, has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ k) x y) := by
  rintro dep k deps deps' ⟨hw, hm⟩
  constructor
  · exact fun h => dep_steps_sound_maybe_cyclic_len dep k ⟨hw, h, hm⟩
  · rintro ⟨hl, x, y, hp⟩
    exact dep_steps_complete_maybe_cyclic_len dep k x y ⟨hw, hm, hl, hp⟩

/- HOL4: !dep k' deps' deps k k''.
    dep_steps_inv dep k deps k' deps'
    /\ dep_steps dep k' deps' = Acyclic k''
    ==> dep_steps_inv dep k deps k'' [] -/
theorem dep_steps_sound_acyclic' :
    ∀ dep k' deps' deps k k'', dep_steps_inv dep k deps k' deps' ∧ dep_steps dep k' deps' = Acyclic k'' →
      dep_steps_inv dep k deps k'' [] := by
  intro dep j
  induction j with
  | zero =>
    rintro ys xs k l ⟨hi, hr⟩
    cases ys with
    | nil => have he : 0 = l := ext_step.Acyclic.inj hr; simpa only [← he] using hi
    | cons a ys => simp [dep_steps] at hr
  | succ j ih =>
    rintro ys xs k l ⟨hi, hr⟩
    cases ys with
    | nil => have he : j+1 = l := ext_step.Acyclic.inj hr; simpa only [← he] using hi
    | cons a ys =>
      cases hs : dep_step dep (a::ys) [] with
      | inl zs =>
        have hi' := _root_.Aux.M15PartA.advance_steps_inv dep xs (a::ys) zs k j hi (by simp) hs
        exact ih zs xs k l ⟨hi', by simpa only [dep_steps, hs] using hr⟩
      | inr e =>
        have he : e = Acyclic l := by simpa only [dep_steps, hs] using hr
        exact (dep_step_INR.1 dep (a::ys) [] l (he ▸ hs)).elim

/- HOL4: !dep k k'. wf_pqs dep
    /\ dep_steps dep k dep = Acyclic k'
    ==> dep_steps_inv dep k dep k' [] -/
theorem dep_steps_sound_acyclic :
    ∀ dep k k', wf_pqs dep ∧ dep_steps dep k dep = Acyclic k' → dep_steps_inv dep k dep k' [] := by
  rintro dep k k' ⟨hw, hr⟩
  apply dep_steps_sound_acyclic' dep k dep dep k k' ⟨?_, hr⟩
  refine ⟨?_, Nat.le_refl _, ?_, ?_⟩
  · exact (wf_pqs_APPEND _ _).mpr ⟨(wf_pqs_APPEND _ _).mpr ⟨hw, hw⟩, hw⟩
  · rw [Nat.sub_self]; rfl
  · intro zs h; omega

/- HOL4: !dep k deps k'.
    dep_steps_inv dep k deps k' []
    ==> dep_steps dep k deps = Acyclic k' -/
theorem dep_steps_complete_acyclic'' :
    ∀ dep k deps k', dep_steps_inv dep k deps k' [] → dep_steps dep k deps = Acyclic k' := by
  intro dep k xs j hi
  have aux : ∀ m xs j,
      NRC (fun a b => dep_step dep a [] = Sum.inl b) m xs [] →
      (∀ zs, 0 < m ∧ NRC (fun a b => dep_step dep a [] = Sum.inl b) (m-1) xs zs → zs ≠ []) →
      dep_steps dep (m+j) xs = Acyclic j := by
    intro m
    induction m with
    | zero =>
      intro xs j hn _
      change xs = [] at hn
      subst xs
      simp [dep_steps]
    | succ m ih =>
      intro xs j hn hp
      obtain ⟨zs, hz, ht⟩ := hn
      cases xs with
      | nil =>
        obtain ⟨ws, hw⟩ := NRC_shorter (m+1) (fun a b => dep_step dep a [] = Sum.inl b) [] [] ⟨zs, hz, ht⟩ m (by omega)
        have hn := hp ws ⟨by omega, by simpa using hw⟩
        have he : ws = [] := by
          have hh := NRC_dep_step_NULL m dep ws hw
          cases ws with
          | nil => rfl
          | cons => exact False.elim hh
        exact (hn he).elim
      | cons x xs =>
        have hp' : ∀ ws, 0 < m ∧ NRC (fun a b => dep_step dep a [] = Sum.inl b) (m-1) zs ws → ws ≠ [] := by
          rintro ws ⟨hm, hw⟩
          apply hp ws
          refine ⟨by omega, ?_⟩
          simp only [Nat.add_sub_cancel]
          rw [show m = Nat.succ (m-1) by omega]
          exact ⟨zs, hz, hw⟩
        simpa [dep_steps, hz, Nat.succ_add] using ih zs j ht hp'
  have hh := aux (k-j) xs j hi.2.2.1 hi.2.2.2
  simpa only [Nat.sub_add_cancel hi.2.1] using hh

/- HOL4: !dep k k'.
    dep_steps_inv dep k dep k' []
    ==> dep_steps dep k dep = Acyclic k' -/
theorem dep_steps_complete_acyclic' :
    ∀ dep k k', dep_steps_inv dep k dep k' [] → dep_steps dep k dep = Acyclic k' := by
  intro dep k k' h
  exact dep_steps_complete_acyclic'' dep k dep k' h

/- HOL4: !k dep k'. wf_pqs dep /\ monotone (CURRY $ set dep)
  /\ k' <= SUC k
  /\ (!l. 0 < l /\ l <= SUC k - k' ==>
    composable_len (CURRY $ set dep) l /\ ~(cyclic_len (CURRY $ set dep) $ SUC l))
  /\ ~NULL dep
  /\ (1 < SUC k - k' ==> ?x y. has_path_to (CURRY $ set dep) (SUC k - k') x y)
  /\ (!x y. ~has_path_to (CURRY $ set dep) (SUC $ SUC k - k') x y)
  ==> dep_steps dep (SUC k) dep = Acyclic k' -/
theorem dep_steps_complete_acyclic_len :
    ∀ k dep k', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧ k' ≤ Nat.succ k ∧
      (∀ l, 0 < l ∧ l ≤ Nat.succ k - k' →
        composable_len (CURRY (LIST_TO_SET dep)) l ∧ ¬ cyclic_len (CURRY (LIST_TO_SET dep)) (Nat.succ l)) ∧
    ¬ NULL dep ∧ (1 < Nat.succ k - k' → ∃ x y, has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ k - k') x y) ∧
      (∀ x y, ¬ has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (Nat.succ k - k')) x y) →
      dep_steps dep (Nat.succ k) dep = Acyclic k' := by
  rintro k dep j ⟨hw, hm, hj, hl, hn, hex, hp⟩
  obtain ⟨ys, hi⟩ := (dep_steps_inv_eq' () () dep (k+1) j ⟨hw, hm, hn, hj⟩).mpr ⟨hex, hl⟩
  have he : ys = [] := by
    cases ys with
    | nil => rfl
    | cons pq ys =>
      have hwy : wf_pqs (pq::ys) := ((wf_pqs_APPEND _ _).mp hi.1).2
      have hpath := (dep_steps_inv_has_path_to (k+1) j dep (pq::ys) ⟨hw, hm, hi⟩ pq
        (by exact ⟨hwy.1, trivial⟩)).mp
          ⟨pq.2, by simp, equiv_refl pq.2 hwy.1.2⟩
      exact (hp pq.1 pq.2 hpath).elim
  subst ys
  exact dep_steps_complete_acyclic'' dep (k+1) dep j hi

/- HOL4: !dep k k'. wf_pqs dep
    /\ dep_steps dep (SUC k) dep = Acyclic k'
    ==> k' <= SUC k -/
theorem dep_steps_acyclic_LESS_OR :
    ∀ dep k k', wf_pqs dep ∧ dep_steps dep (Nat.succ k) dep = Acyclic k' → k' ≤ Nat.succ k := by
  intro dep k k' h
  exact (dep_steps_sound_acyclic dep (k+1) k' h).2.1

/- HOL4: !dep k k' x y. wf_pqs dep /\ monotone (CURRY $ set dep)
    /\ dep_steps dep k dep = Acyclic k'
    /\ ~NULL dep
    ==> ~has_path_to (CURRY $ set dep) (SUC $ k - k') x y -/
theorem dep_steps_acyclic_NOT_has_path_to :
    ∀ dep k k' x y, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧ dep_steps dep k dep = Acyclic k' ∧
      ¬ NULL dep → ¬ has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (k - k')) x y := by
  rintro dep k k' x y ⟨hw, hm, ha, _⟩ hp
  have hi := dep_steps_sound_acyclic dep k k' ⟨hw, ha⟩
  have hxy := has_path_to_is_const_or_type _ _ _ _ hp
  have he := dep_steps_inv_has_path_to k k' dep [] ⟨hw, hm, hi⟩ (x,y)
    (by simp [wf_pqs, EVERY, hxy])
  obtain ⟨z, hz, _⟩ := he.mpr hp
  exact List.not_mem_nil hz

/- HOL4: !dep l k k' x y. wf_pqs dep /\ monotone (CURRY $ set dep)
    /\ dep_steps dep k dep = Acyclic k'
    /\ ~NULL dep
    /\ SUC $ k - k' <= l
    ==> ~has_path_to (CURRY $ set dep) l x y -/
theorem dep_steps_acyclic_NOT_has_path_to' :
    ∀ dep l k k' x y, wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧ dep_steps dep k dep = Acyclic k' ∧
      ¬ NULL dep ∧ Nat.succ (k - k') ≤ l → ¬ has_path_to (CURRY (LIST_TO_SET dep)) l x y := by
  rintro dep l k k' x y ⟨hw, hm, ha, hn, hl⟩ hp
  by_cases he : l = Nat.succ (k-k')
  · subst l
    exact dep_steps_acyclic_NOT_has_path_to dep k k' x y ⟨hw, hm, ha, hn⟩ hp
  · have hl2 : 2 ≤ l := by omega
    have hp' : has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (Nat.succ (l-2))) x y := by
      simpa only [show Nat.succ (Nat.succ (l-2)) = l by omega] using hp
    obtain ⟨z, hz⟩ := has_path_to_shorten' (l-2) (k-k') _ x y
      ⟨(wf_dep_wf_pqs dep).mpr hw, hp', by omega⟩
    exact dep_steps_acyclic_NOT_has_path_to dep k k' x z ⟨hw, hm, ha, hn⟩ hz

/- HOL4: !k dep k' x y. wf_pqs dep /\ monotone (CURRY $ set dep)
    /\ dep_steps dep (SUC k) dep = Acyclic k'
    /\ ~NULL dep
    ==>
      ((!l. 0 < l /\ l <= SUC k - k' ==>
        composable_len (CURRY $ set dep) l /\ ~(cyclic_len (CURRY $ set dep) $ SUC l))
      /\ (1 < SUC k - k' ==> ?x y. has_path_to (CURRY $ set dep) (SUC k - k') x y)
      /\ (!x y. ~has_path_to (CURRY $ set dep) (SUC $ SUC k - k') x y)) -/
theorem dep_steps_sound_acyclic_len' {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ k dep k' (x : α) (y : β), wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      dep_steps dep (Nat.succ k) dep = Acyclic k' ∧ ¬ NULL dep → (∀ l, 0 < l ∧ l ≤ Nat.succ k - k' →
        composable_len (CURRY (LIST_TO_SET dep)) l ∧ ¬ cyclic_len (CURRY (LIST_TO_SET dep)) (Nat.succ l)) ∧
    (1 < Nat.succ k - k' →
        ∃ (x : Node) (y : Node), has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ k - k') x y) ∧
    ∀ (x : Node) (y : Node), ¬ has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (Nat.succ k - k')) x y := by
  rintro k dep k' _ _ ⟨hw, hm, ha, hn⟩
  have hi := dep_steps_sound_acyclic dep (k+1) k' ⟨hw, ha⟩
  have he := (dep_steps_inv_eq' () () dep (k+1) k' ⟨hw, hm, hn, hi.2.1⟩).mp ⟨[], hi⟩
  exact ⟨he.2, he.1, fun x y => dep_steps_acyclic_NOT_has_path_to dep (k+1) k' x y ⟨hw, hm, ha, hn⟩⟩

/- HOL4: !k dep k' x y. wf_pqs dep /\ monotone (CURRY $ set dep)
    /\ dep_steps dep k dep = Acyclic k' /\ 0 < k
    /\ ~NULL dep
    ==> !l. l <= k - k'
      ==> ~(cyclic_len (CURRY $ set dep) l) /\ composable_len (CURRY $ set dep) l -/
theorem dep_steps_sound_acyclic_len {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ k dep k' (x : α) (y : β), wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      dep_steps dep k dep = Acyclic k' ∧ 0 < k ∧ ¬ NULL dep → ∀ l, l ≤ k - k' →
      ¬ cyclic_len (CURRY (LIST_TO_SET dep)) l ∧ composable_len (CURRY (LIST_TO_SET dep)) l := by
  rintro k dep j _ _ ⟨hw, hm, ha, hk, hn⟩ l hl
  have hke : Nat.succ (k-1) = k := by omega
  have hp := (dep_steps_sound_acyclic_len' (k-1) dep j () ()
    ⟨hw, hm, by simpa only [hke] using ha, hn⟩).1
  rw [hke] at hp
  by_cases hl0 : l = 0
  · subst l
    exact ⟨cyclic_len_simps _, composable_len_simps _⟩
  refine ⟨?_, (hp l ⟨by omega, hl⟩).1⟩
  by_cases hl1 : l = 1
  · subst l
    intro hc
    exact (hp 1 ⟨by omega, hl⟩).2
      (NOT_cyclic_len_TWO_ONE _ ⟨(wf_dep_wf_pqs dep).mpr hw, hm, hc⟩)
  · have he : Nat.succ (l-1) = l := by omega
    simpa only [he] using (hp (l-1) ⟨by omega, by omega⟩).2

/- HOL4: !dep k k'. wf_pqs dep /\ monotone (CURRY $ set dep) /\ ~NULL dep /\ 0 < k
  ==> (
    dep_steps dep k dep = Acyclic k'
    <=> (
      k' <= k
      /\ (!x y. ~has_path_to (CURRY $ set dep) (SUC $ k - k') x y)
      /\ (1 < k - k' ==> ?x y. has_path_to (CURRY $ set dep) (k - k') x y)
      /\ !l. 0 < l /\ l <= k - k' ==>
          composable_len (CURRY $ set dep) l
          /\ ~(cyclic_len (CURRY $ set dep) $ SUC l))
  ) -/
theorem dep_steps_eq_acyclic_len :
    ∀ dep k k', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧ ¬ NULL dep ∧ 0 < k →
      (dep_steps dep k dep = Acyclic k' ↔
        k' ≤ k ∧ (∀ x y, ¬ has_path_to (CURRY (LIST_TO_SET dep)) (Nat.succ (k - k')) x y) ∧ (1 < k - k' →
        ∃ x y, has_path_to (CURRY (LIST_TO_SET dep)) (k - k') x y) ∧ ∀ l, 0 < l ∧ l ≤ k - k' →
    composable_len (CURRY (LIST_TO_SET dep)) l ∧ ¬ cyclic_len (CURRY (LIST_TO_SET dep)) (Nat.succ l)) := by
  rintro dep k k' ⟨hw, hm, hn, hk⟩
  cases k with
  | zero => omega
  | succ k =>
    constructor
    · intro ha
      obtain ⟨h1, h2, h3⟩ := dep_steps_sound_acyclic_len' k dep k' () () ⟨hw, hm, ha, hn⟩
      exact ⟨dep_steps_acyclic_LESS_OR dep k k' ⟨hw, ha⟩, h3, h2, h1⟩
    · rintro ⟨hle, h3, h2, h1⟩
      exact dep_steps_complete_acyclic_len k dep k' ⟨hw, hm, hle, h1, hn, h2, h3⟩

/- HOL4: !k dep k'. wf_pqs dep /\ monotone (CURRY $ set dep)
    /\ dep_steps dep (SUC k) dep = Acyclic k'
    /\ ~NULL dep
    ==> ~cyclic_dep (CURRY $ set dep) /\ composable_dep (CURRY $ set dep) -/
theorem dep_steps_acyclic_sound :
    ∀ k dep k', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      dep_steps dep (Nat.succ k) dep = Acyclic k' ∧ ¬ NULL dep →
      ¬ cyclic_dep (CURRY (LIST_TO_SET dep)) ∧ composable_dep (CURRY (LIST_TO_SET dep)) := by
  rintro k dep j ⟨hw, hm, ha, hn⟩
  have hwd := (wf_dep_wf_pqs dep).mpr hw
  have small := dep_steps_sound_acyclic_len (k+1) dep j () () ⟨hw, hm, ha, by omega, hn⟩
  have large := dep_steps_acyclic_NOT_has_path_to' dep
  constructor
  · intro hc
    obtain ⟨n, x, y, hp, hi⟩ := (cyclic_dep_eq _ hwd).mp hc
    by_cases hle : n ≤ (k+1)-j
    · exact (small n hle).1 ⟨x, y, hp, hi⟩
    · exact large n (k+1) j x y ⟨hw, hm, ha, hn, by omega⟩ hp
  · apply (composable_dep_eq' _ hwd).mpr
    rintro n x y p q ⟨hd, hp⟩
    by_cases hle : n ≤ (k+1)-j
    · exact (small n hle).2 x y (p,q) ⟨hp, hd⟩
    · exact (large n (k+1) j x y ⟨hw, hm, ha, hn, by omega⟩ hp).elim

/- HOL4: TC $ CURRY EMPTY = CURRY EMPTY -/
theorem TC_CURRY_EMPTY {α : Type} [Nonempty α] :
    TC (CURRY (HOL.EMPTY : HOL.set (α × α))) = CURRY (HOL.EMPTY : HOL.set (α × α)) := by
  funext x y
  apply propext
  constructor
  · intro h
    induction h with
    | base x y h => exact h
    | step x y z h h' ih ih' => exact ih.elim
  · intro h; exact h.elim

/- HOL4: subst_clos $ CURRY EMPTY = CURRY EMPTY -/
theorem subst_clos_CURRY_EMPTY :
    subst_clos (CURRY HOL.EMPTY) = CURRY HOL.EMPTY := by
  funext x y
  apply propext
  constructor
  · rintro ⟨a,b,s,_,_,h⟩; exact h.elim
  · intro h; exact h.elim

/- HOL4: !dep k k'. wf_pqs dep /\ monotone (CURRY $ set dep)
    /\ dep_steps dep (SUC k) dep = Acyclic k'
    ==> terminating $ TC $ subst_clos (CURRY $ set dep) -/
theorem dep_steps_acyclic_sound' :
    ∀ dep k k', wf_pqs dep ∧ monotone (CURRY (LIST_TO_SET dep)) ∧
      dep_steps dep (Nat.succ k) dep = Acyclic k' → terminating (TC (subst_clos (CURRY (LIST_TO_SET dep)))) := by
  rintro dep k k' ⟨hw, hm, ha⟩
  by_cases hn : NULL dep
  · have he : dep = [] := by cases dep <;> simp_all [NULL]
    subst dep
    rw [show LIST_TO_SET ([] : List (Node × Node)) = HOL.EMPTY by
      funext x; exact propext (by simp [LIST_TO_SET, HOL.EMPTY]),
      subst_clos_CURRY_EMPTY, TC_CURRY_EMPTY]
    intro B h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx, fun y hy => hy.elim⟩
  · obtain ⟨hcy, hco⟩ := dep_steps_acyclic_sound k dep k' ⟨hw, hm, ha, hn⟩
    apply Classical.byContradiction
    intro ht
    exact hcy (not_terminating_imp_cyclic _ ⟨hm, hco, (wf_dep_wf_pqs dep).mpr hw,
      _root_.Aux.M15PartA.finite_list dep, ht⟩)

/- HOL4: !ctxt.
    ctxt extends [] ⇒
    monotone $ dependency ctxt -/
theorem monotone_dependency_extends_nil :
    ∀ ctxt, overloading_holSyntax.«extends» ctxt [] → monotone (dependency ctxt) := by
  intro ctxt h x y hd
  exact (_root_.Aux.M15PartA.every_mem _ _).mpr fun v hv => dependency_FV_mono ctxt x y ⟨h, hd⟩ v hv

/- HOL4: !ctxt.
    good_constspec_names ctxt ⇒
    monotone $ dependency ctxt -/
theorem monotone_dependency_good_constspec_names :
    ∀ ctxt, good_constspec_names ctxt → monotone (dependency ctxt) := by
  intro ctxt h x y hd
  exact (_root_.Aux.M15PartA.every_mem _ _).mpr fun v hv => dependency_FV_mono_lemma ctxt x y ⟨hd, h⟩ v hv

/- HOL4: !ctxt k k'.
    let dep = dependency_compute ctxt
    in dep_steps dep (SUC k) dep = Acyclic k'
      /\ good_constspec_names ctxt
      ==> terminating $ TC $ subst_clos $ dependency ctxt -/
theorem dep_steps_acyclic_sound'' :
    ∀ ctxt k k',
      let dep := dependency_compute ctxt
      dep_steps dep (Nat.succ k) dep = Acyclic k' ∧ good_constspec_names ctxt →
        terminating (TC (subst_clos (dependency ctxt))) := by
  intro ctxt k k'
  dsimp only
  intro h
  have hm := monotone_dependency_good_constspec_names ctxt h.2
  have hw := (wf_dep_wf_pqs (dependency_compute ctxt)).mp (by
    rw [DEPENDENCY_EQUIV]
    exact wf_dep_dependency_ctxt ctxt)
  have hm' : monotone (CURRY (LIST_TO_SET (dependency_compute ctxt))) := by
    rwa [DEPENDENCY_EQUIV]
  have ht := dep_steps_acyclic_sound' (dependency_compute ctxt) k k' ⟨hw, hm', h.1⟩
  rwa [DEPENDENCY_EQUIV] at ht

end holSyntaxCyclicity
