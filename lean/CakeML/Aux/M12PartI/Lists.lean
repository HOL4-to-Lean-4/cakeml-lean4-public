import CakeML.Misc.Misc

open Classical HOL
noncomputable section

namespace Aux.M12PartI

theorem el_replicate {α : Type} [Nonempty α] (a : α) : ∀ n i,
    i < n → EL i (List.replicate n a) = a := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero => simp [List.replicate_succ, EL, HD]
    | succ i => simpa [List.replicate_succ, EL, TL] using ih i (by omega)

theorem el_mem {α : Type} [Nonempty α] (l : List α) (i : Nat)
    (hi : i < LENGTH l) : MEM (EL i l) l := by
  rw [Aux.EL_eq i l hi]
  exact List.getElem_mem hi

theorem el_take {α : Type} [Nonempty α] (l : List α) (n i : Nat)
    (hi : i < n) : EL i (TAKE n l) = EL i l := by
  induction i generalizing n l with
  | zero => cases n <;> cases l <;> simp_all [TAKE, EL, HD]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases l with
      | nil => rfl
      | cons a l => simpa [TAKE, EL, TL] using ih l n (by omega)

theorem sorted_of_indices {α : Type} [Nonempty α] (R : α → α → Prop)
    (l : List α) (h : ∀ i j, i ≤ j → j < LENGTH l → R (EL i l) (EL j l)) :
    SORTED R l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      refine ⟨?_, ih ?_⟩
      · simpa only [EL, HD, TL] using h 0 1 (by omega) (by simp [LENGTH])
      · intro i j hij hj
        simpa only [EL, TL] using h (i + 1) (j + 1) (by omega) (by simpa [LENGTH] using hj)

theorem nodup_map_filter {α β : Type} (f : α → β) (P : α → Prop) (l : List α)
    (h : (MAP f l).Nodup) : (MAP f (FILTER P l)).Nodup := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    have hn := List.nodup_cons.mp h
    by_cases ha : P a
    · rw [FILTER, if_pos ha]
      apply List.nodup_cons.mpr
      refine ⟨?_, ih hn.2⟩
      intro hm
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
      have hx' : MEM x l := by
        rw [Aux.FILTER_eq] at hx
        exact (List.mem_filter.mp hx).1
      exact hn.1 (List.mem_map.mpr ⟨x, hx', he⟩)
    · simpa only [FILTER, if_neg ha] using ih hn.2

theorem filter_eq_self {α : Type} (P : α → Prop) (l : List α)
    (h : ∀ x, MEM x l → P x) : FILTER P l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [FILTER, if_pos (h a (List.mem_cons_self)), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem mem_filter_iff {α : Type} (P : α → Prop) (l : List α) (x : α) :
    MEM x (FILTER P l) ↔ MEM x l ∧ P x := by
  rw [Aux.FILTER_eq]
  simp [MEM]

theorem filter_filter {α : Type} (P Q : α → Prop) (l : List α) :
    FILTER P (FILTER Q l) = FILTER (fun x => Q x ∧ P x) l := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases hp : P a <;> by_cases hq : Q a <;> simp [FILTER, hp, hq, ih]

theorem filter_congr {α : Type} (P Q : α → Prop) (l : List α)
    (h : ∀ x, MEM x l → (P x ↔ Q x)) : FILTER P l = FILTER Q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    by_cases hp : P a
    · simp only [FILTER, if_pos hp, if_pos (ha.mp hp), ht]
    · simp only [FILTER, if_neg hp, if_neg (fun hq => hp (ha.mpr hq)), ht]

theorem nodup_filter {α : Type} (P : α → Prop) (l : List α) (h : l.Nodup) :
    (FILTER P l).Nodup := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    have hn := List.nodup_cons.mp h
    by_cases ha : P a
    · rw [FILTER, if_pos ha]
      exact List.nodup_cons.mpr ⟨fun hm => hn.1 ((mem_filter_iff P l a).mp hm).1, ih hn.2⟩
    · simpa only [FILTER, if_neg ha] using ih hn.2

theorem filter_append {α : Type} (P : α → Prop) (l1 l2 : List α) :
    FILTER P (l1 ++ l2) = FILTER P l1 ++ FILTER P l2 := by
  induction l1 with
  | nil => rfl
  | cons a l1 ih => by_cases h : P a <;> simp [FILTER, h, ih]

theorem mem_filter_pred {α : Type} (P : α → Prop) (l : List α) (x : α)
    (hx : MEM x (FILTER P l)) : P x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    by_cases ha : P a
    · simp only [FILTER, if_pos ha, MEM, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact ih hx
    · exact ih (by simpa only [FILTER, if_neg ha] using hx)

theorem perm_filter_remove {α : Type} (c : α) (l : List α)
    (hd : l.Nodup) (hc : c ∈ l) : l.Perm (c :: FILTER (fun x => x ≠ c) l) := by
  induction l with
  | nil => cases hc
  | cons a l ih =>
    have hd := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hc with he | ht
    · subst a
      have hf : FILTER (fun x => x ≠ c) l = l := by
        rw [Aux.FILTER_eq]
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [decide_eq_true_eq]
        intro he; subst x; exact hd.1 hx
      simp only [FILTER, ne_eq, not_true_eq_false, ↓reduceIte, hf]
      exact List.Perm.refl _
    · have ha : a ≠ c := by intro he; subst a; exact hd.1 ht
      simpa only [FILTER, if_pos ha] using
        (List.Perm.cons a (ih hd.2 ht)).trans (List.Perm.swap c a _)

theorem sorted_tail {α : Type} (R : α → α → Prop) (a : α) (l : List α)
    (h : SORTED R (a :: l)) : SORTED R l := by
  cases l with
  | nil => trivial
  | cons b l => exact h.2

theorem sorted_head {α : Type} (R : α → α → Prop)
    (ht : ∀ a b c, R a b → R b c → R a c) (a : α) (l : List α)
    (h : SORTED R (a :: l)) : EVERY (R a) l := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih =>
    refine ⟨h.1, ?_⟩
    have hh := ih b h.2
    apply (Aux.EVERY_iff _ _).mpr
    intro c hc
    exact ht a b c h.1 ((Aux.EVERY_iff _ _).mp hh c hc)

theorem sorted_filter {α : Type} (R : α → α → Prop)
    (ht : ∀ a b c, R a b → R b c → R a c) (P : α → Prop) (l : List α)
    (hs : SORTED R l) : SORTED R (FILTER P l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    have hh := sorted_head R ht a l hs
    have hi := ih (sorted_tail R a l hs)
    by_cases ha : P a
    · simp only [FILTER, if_pos ha]
      cases he : FILTER P l with
      | nil => trivial
      | cons b bs =>
        refine ⟨?_, by simpa only [he] using hi⟩
        apply (Aux.EVERY_iff _ _).mp hh b
        have hm : b ∈ FILTER P l := by rw [he]; exact List.mem_cons_self
        rw [Aux.FILTER_eq] at hm
        exact (List.mem_filter.mp hm).1
    · simpa only [FILTER, if_neg ha] using hi

theorem el_update {α : Type} [Nonempty α] (v : α) :
    ∀ (xs : List α) i n, i < LENGTH xs →
      EL i (LUPDATE v n xs) = if i = n then v else EL i xs := by
  intro xs
  induction xs with
  | nil => intros; simp_all [LENGTH]
  | cons x xs ih =>
    intro i n hi
    cases i <;> cases n <;>
      simp_all [LENGTH, EL, HD, TL, LUPDATE]

theorem int_map_update (s : spt Int) (xs : List Int) (n : Nat) (v : Int)
    (hv : v ≤ 0)
    (h : ∀ i, i < LENGTH xs →
      (0 < EL i xs ↔ sptree.lookup i s = none) ∧
      (EL i xs ≤ 0 ↔ sptree.lookup i s = some (EL i xs))) :
    ∀ i, i < LENGTH (LUPDATE v n xs) →
      (0 < EL i (LUPDATE v n xs) ↔ sptree.lookup i (sptree.insert n v s) = none) ∧
      (EL i (LUPDATE v n xs) ≤ 0 ↔
        sptree.lookup i (sptree.insert n v s) = some (EL i (LUPDATE v n xs))) := by
  intro i hi
  have hib : i < LENGTH xs := by simpa [Aux.LUPDATE_eq, LENGTH] using hi
  rw [el_update v xs i n hib, Aux.lookup_insert]
  by_cases he : i = n
  · simp [he, hv, show ¬ 0 < v by omega]
  · simpa [he] using h i hib

theorem el_update_other {α : Type} [Nonempty α] (v : α) (xs : List α) (i n : Nat)
    (h : i ≠ n) : EL i (LUPDATE v n xs) = EL i xs := by
  induction xs generalizing i n with
  | nil => cases i <;> cases n <;> rfl
  | cons a xs ih =>
    cases i <;> cases n <;> simp_all [EL, LUPDATE, HD, TL]

theorem swap_el {α : Type} [Nonempty α] (xs : List α) (i j k : Nat)
    (hi : i < LENGTH xs) (hj : j < LENGTH xs) :
    EL k (LUPDATE (EL i xs) j (LUPDATE (EL j xs) i xs)) =
      if k = j then EL i xs else if k = i then EL j xs else EL k xs := by
  by_cases hkj : k = j
  · subst k
    rw [el_update]
    · simp
    · simpa [Aux.LUPDATE_eq, LENGTH] using hj
  · rw [el_update_other _ _ k j hkj, if_neg hkj]
    by_cases hki : k = i
    · subst k
      simp [el_update _ _ i i hi]
    · simp [el_update_other _ _ k i hki, hki]

theorem perm_cancel_prefix {α : Type} (pre xs ys : List α)
    (h : (pre ++ xs).Perm (pre ++ ys)) : xs.Perm ys := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact ih (List.Perm.cons_inv h)

theorem perm_cancel_suffix {α : Type} (suf xs ys : List α)
    (h : (xs ++ suf).Perm (ys ++ suf)) : xs.Perm ys := by
  exact perm_cancel_prefix suf xs ys
    (List.perm_append_comm.trans (h.trans List.perm_append_comm))

theorem interval_property (P : Nat → Prop) (xs ys : List Nat) (l r : Nat)
    (hl : l ≤ xs.length) (hr : r ≤ xs.length)
    (hout : ∀ i, i < l ∨ r ≤ i → EL i ys = EL i xs)
    (hin : ∀ i, l ≤ i ∧ i < r → P (EL i xs)) (hp : xs.Perm ys) :
    ∀ i, l ≤ i ∧ i < r → P (EL i ys) := by
  have hlen := hp.length_eq
  have hpre : ys.take l = xs.take l := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have hi : i < l := by simp at h1; omega
    have hib : i < xs.length := by omega
    have hiy : i < ys.length := by omega
    simpa only [List.getElem_take, Aux.EL_eq _ _ hib, Aux.EL_eq _ _ hiy] using
      hout i (Or.inl hi)
  have hsuf : ys.drop r = xs.drop r := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    have hib : r + i < xs.length := by simp at h2; omega
    have hiy : r + i < ys.length := by omega
    simpa only [List.getElem_drop, Aux.EL_eq _ _ hib, Aux.EL_eq _ _ hiy] using
      hout (r + i) (Or.inr (by omega))
  intro i hi
  have hlr : l ≤ r := by omega
  have hsplit : ∀ zs : List Nat, zs.take l ++ (zs.drop l).take (r - l) ++ zs.drop r = zs := by
    intro zs
    rw [← List.take_add, Nat.add_sub_of_le hlr, List.take_append_drop]
  have hp' : ((xs.take l ++ (xs.drop l).take (r - l)) ++ xs.drop r).Perm
      ((xs.take l ++ (ys.drop l).take (r - l)) ++ xs.drop r) := by
    rw [hsplit xs, ← hpre, ← hsuf, hsplit ys]
    exact hp
  have hmid := perm_cancel_prefix (xs.take l) _ _ (perm_cancel_suffix (xs.drop r) _ _ hp')
  have hib : i < ys.length := by omega
  have hiy : i - l < ((ys.drop l).take (r - l)).length := by simp; omega
  have hym : EL i ys ∈ (ys.drop l).take (r - l) := by
    have hh := List.getElem_mem hiy
    simpa [Aux.EL_eq _ _ hib, show l + (i - l) = i by omega] using hh
  have hxm := hmid.mem_iff.mpr hym
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hxm
  have hjb : l + j < xs.length := by simp at hj; omega
  have hjr : l + j < r := by simp at hj; omega
  have hh := hin (l + j) ⟨by omega, hjr⟩
  rw [Aux.EL_eq _ _ hjb] at hh
  simp only [List.getElem_take, List.getElem_drop] at he
  exact he ▸ hh

def overwrite {α : Type} : List α → Nat → List α → List α
  | [], _, xs => xs
  | a :: as, n, xs => overwrite as (n + 1) (LUPDATE a n xs)

theorem overwrite_length {α : Type} (l : List α) (n : Nat) (xs : List α) :
    LENGTH (overwrite l n xs) = LENGTH xs := by
  induction l generalizing n xs with
  | nil => rfl
  | cons a as ih => simp [overwrite, ih, Aux.LUPDATE_eq, LENGTH]

theorem overwrite_cons {α : Type} (l : List α) (n : Nat) (x : α) (xs : List α) :
    overwrite l (n + 1) (x :: xs) = x :: overwrite l n xs := by
  induction l generalizing n xs with
  | nil => rfl
  | cons a as ih => simp [overwrite, LUPDATE, ih]

theorem overwrite_zero {α : Type} (l xs : List α) (h : LENGTH l ≤ LENGTH xs) :
    overwrite l 0 xs = l ++ DROP (LENGTH l) xs := by
  induction l generalizing xs with
  | nil => simp [overwrite, DROP]
  | cons a as ih =>
    cases xs with
    | nil => simp [LENGTH] at h
    | cons x xs =>
      simp only [overwrite, LUPDATE, overwrite_cons]
      rw [ih xs (by simpa [LENGTH] using h)]
      simp [LENGTH, DROP]

theorem overwrite_split {α : Type} (l : List α) (n : Nat) (xs : List α)
    (h : n + LENGTH l ≤ LENGTH xs) :
    overwrite l n xs = TAKE n xs ++ l ++ DROP (n + LENGTH l) xs := by
  induction n generalizing xs with
  | zero => simpa [TAKE] using overwrite_zero l xs (by simpa using h)
  | succ n ih =>
    cases xs with
    | nil => simp [LENGTH] at h
    | cons x xs =>
      rw [overwrite_cons, ih xs (by simp only [LENGTH] at h ⊢; simp only [List.length_cons] at h; omega)]
      simp [TAKE, DROP, LENGTH, Nat.succ_add]

theorem overwrite_properties {α : Type} (l : List α) (n : Nat) (xs : List α)
    (h : n + LENGTH l ≤ LENGTH xs) :
    TAKE n (overwrite l n xs) = TAKE n xs ∧
    TAKE (LENGTH l) (DROP n (overwrite l n xs)) = l := by
  rw [overwrite_split l n xs h]
  have hn : n ≤ xs.length := by simpa [LENGTH] using Nat.le_trans (Nat.le_add_right n (LENGTH l)) h
  have hp : (TAKE n xs).length = n := by simp [TAKE, Nat.min_eq_left hn]
  constructor
  · simp [TAKE, List.take_append, hp, Nat.min_eq_left hn]
  · simp [TAKE, DROP, List.drop_append, hp, Nat.min_eq_left hn, LENGTH]

end Aux.M12PartI
