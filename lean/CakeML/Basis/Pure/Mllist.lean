/-
  Translation of CakeML `basis/pure/mllistScript.sml` (milestone 1).
  Everything of HOL4 theory `mllist` is in namespace `mllist`.
-/
import CakeML.Misc.Misc
open Classical

noncomputable section

namespace mllist
open HOL

/-! Auxiliary lemmas (not HOL4 theorems). -/

theorem _root_.Aux.FOLDRi_snoc {α β : Type} :
    ∀ (l : List α) (g : Nat → α → β → β) (e : β) (x : α),
      FOLDRi g e (l ++ [x]) = FOLDRi g (g l.length x e) l
  | [], g, e, x => by simp [FOLDRi]
  | h :: t, g, e, x => by
    simp only [List.cons_append, FOLDRi, List.length_cons]
    rw [Aux.FOLDRi_snoc t]

theorem _root_.Aux.PartB_SNOC_eq {α : Type} (x : α) : ∀ (l : List α), SNOC x l = l ++ [x]
  | [] => rfl
  | h :: t => by simp [SNOC, Aux.PartB_SNOC_eq x t]

theorem _root_.Aux.PartB_GENLIST_eq {α : Type} (f : Nat → α) : ∀ (n : Nat), GENLIST f n = (List.range n).map f
  | 0 => rfl
  | n + 1 => by simp [GENLIST, Aux.PartB_SNOC_eq, Aux.PartB_GENLIST_eq f n, List.range_succ]

theorem _root_.Aux.FUNPOW_succ (n : Nat) : ∀ (x : Nat), FUNPOW Nat.succ n x = x + n := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; simp only [FUNPOW, ih]; omega

theorem _root_.Aux.PartB_REV_eq {α : Type} : ∀ (l acc : List α), REV l acc = l.reverse ++ acc
  | [], acc => by simp [REV]
  | h :: t, acc => by simp [REV, Aux.PartB_REV_eq t]

theorem _root_.Aux.PartB_FILTER_eq {α : Type} (P : α → Prop) : ∀ (l : List α),
    FILTER P l = l.filter (fun y => decide (P y))
  | [] => by simp [FILTER]
  | h :: t => by
    by_cases hp : P h <;> simp [FILTER, List.filter, hp, Aux.PartB_FILTER_eq P t]

theorem _root_.Aux.PartB_FILTER_eq_replicate {α : Type} (x : α) : ∀ (l : List α),
    FILTER (fun y => x = y) l = List.replicate (l.count x) x
  | [] => by simp [FILTER]
  | h :: t => by
    by_cases hp : x = h
    · subst hp; simp [FILTER, Aux.PartB_FILTER_eq_replicate x t, List.replicate_succ]
    · have : ¬ (h = x) := fun e => hp e.symm
      simp [FILTER, hp, this, Aux.PartB_FILTER_eq_replicate x t]

theorem _root_.Aux.PartB_PERM_iff {α : Type} (l1 l2 : List α) : PERM l1 l2 ↔ l1.Perm l2 := by
  rw [List.perm_iff_count]
  unfold PERM
  simp only [Aux.PartB_FILTER_eq_replicate]
  constructor
  · intro h a
    have := congrArg List.length (h a)
    simpa using this
  · intro h a; rw [h a]

theorem _root_.Aux.merge_tail_eq {α : Type} (negate : Prop) (R : α → α → Prop) :
    ∀ (xs ys acc : List α),
      merge_tail negate R xs ys acc = (merge (fun x y => R x y ≠ negate) xs ys).reverse ++ acc
  | [], [], acc => by simp [merge_tail, merge]
  | x :: l, [], acc => by simp [merge_tail, merge, Aux.PartB_REV_eq]
  | [], y :: l, acc => by simp [merge_tail, merge, Aux.PartB_REV_eq]
  | x :: l1, y :: l2, acc => by
    rw [merge_tail, merge]
    by_cases h : R x y ≠ negate
    · rw [if_pos h, if_pos h, Aux.merge_tail_eq negate R l1 (y :: l2) (x :: acc)]; simp
    · rw [if_neg h, if_neg h, Aux.merge_tail_eq negate R (x :: l1) l2 (y :: acc)]; simp

theorem _root_.Aux.merge_perm {α : Type} (S : α → α → Prop) :
    ∀ (xs ys : List α), (merge S xs ys).Perm (xs ++ ys)
  | [], [] => by simp [merge]
  | x :: l, [] => by simp [merge]
  | [], y :: l => by simp [merge]
  | x :: l1, y :: l2 => by
    rw [merge]
    by_cases h : S x y
    · simp only [h, if_true]
      exact (Aux.merge_perm S l1 (y :: l2)).cons x
    · simp only [h, if_false]
      refine ((Aux.merge_perm S (x :: l1) l2).cons y).trans ?_
      exact (List.perm_middle).symm

theorem _root_.Aux.merge_head {α : Type} (S : α → α → Prop) :
    ∀ (xs ys : List α) (z : α), (merge S xs ys).head? = some z → xs.head? = some z ∨ ys.head? = some z
  | [], [], z => by simp [merge]
  | x :: l, [], z => by simp [merge]
  | [], y :: l, z => by simp [merge]
  | x :: l1, y :: l2, z => by
    rw [merge]
    by_cases h : S x y
    · simp only [h, if_true, List.head?_cons, Option.some.injEq]; exact Or.inl
    · simp only [h, if_false, List.head?_cons, Option.some.injEq]; exact Or.inr

theorem _root_.Aux.SORTED_cons {α : Type} (Q : α → α → Prop) (x : α) (l : List α) :
    SORTED Q (x :: l) ↔ SORTED Q l ∧ ∀ y, l.head? = some y → Q x y := by
  cases l with
  | nil => simp [SORTED]
  | cons y t => simp [SORTED, And.comm]

theorem _root_.Aux.merge_sorted {α : Type} (S Q : α → α → Prop)
    (h1 : ∀ x y, S x y → Q x y) (h2 : ∀ x y, ¬ S x y → Q y x) :
    ∀ (xs ys : List α), SORTED Q xs → SORTED Q ys → SORTED Q (merge S xs ys)
  | [], [], _, _ => by simp [merge, SORTED]
  | x :: l, [], hx, _ => by simpa [merge] using hx
  | [], y :: l, _, hy => by simpa [merge] using hy
  | x :: l1, y :: l2, hx, hy => by
    rw [merge]
    by_cases h : S x y
    · simp only [h, if_true]
      rw [Aux.SORTED_cons] at hx ⊢
      refine ⟨Aux.merge_sorted S Q h1 h2 l1 (y :: l2) hx.1 hy, ?_⟩
      intro z hz
      rcases Aux.merge_head S l1 (y :: l2) z hz with hz | hz
      · exact hx.2 z hz
      · simp at hz; subst hz; exact h1 _ _ h
    · simp only [h, if_false]
      rw [Aux.SORTED_cons] at hy ⊢
      refine ⟨Aux.merge_sorted S Q h1 h2 (x :: l1) l2 hx hy.1, ?_⟩
      intro z hz
      rcases Aux.merge_head S (x :: l1) l2 z hz with hz | hz
      · simp at hz; subst hz; exact h2 _ _ h
      · exact hy.2 z hz

theorem _root_.Aux.SORTED_append_single {α : Type} (Q : α → α → Prop) (x : α) :
    ∀ (l : List α), SORTED Q (l ++ [x]) ↔ SORTED Q l ∧ ∀ y, l.getLast? = some y → Q y x
  | [] => by simp [SORTED]
  | [a] => by simp [SORTED]
  | a :: b :: t => by
    have ih := Aux.SORTED_append_single Q x (b :: t)
    simp only [List.cons_append] at ih ⊢
    simp only [SORTED] at ⊢
    rw [ih]
    simp [List.getLast?_cons_cons, and_assoc]

theorem _root_.Aux.SORTED_reverse {α : Type} (Q : α → α → Prop) :
    ∀ (l : List α), SORTED Q l.reverse ↔ SORTED (fun a b => Q b a) l
  | [] => by simp [SORTED]
  | x :: t => by
    rw [List.reverse_cons, Aux.SORTED_append_single, Aux.SORTED_reverse Q t, Aux.SORTED_cons]
    simp [List.getLast?_reverse]

theorem _root_.Aux.sort2_tail_cases {α : Type} (neg : Prop) (R : α → α → Prop) (x y : α) :
    sort2_tail neg R x y = (if neg then (sort2 R x y).reverse else sort2 R x y) := by
  unfold sort2_tail sort2
  by_cases hn : neg <;> by_cases h : R x y <;> simp [hn, h]

theorem _root_.Aux.sort3_tail_cases {α : Type} (neg : Prop) (R : α → α → Prop) (x y z : α) :
    sort3_tail neg R x y z = (if neg then (sort3 R x y z).reverse else sort3 R x y z) := by
  unfold sort3_tail sort3
  by_cases hn : neg <;> by_cases h1 : R x y <;> by_cases h2 : R y z <;> by_cases h3 : R x z <;>
    simp [hn, h1, h2, h3]

theorem _root_.Aux.sort2_tail_perm {α : Type} (neg : Prop) (R : α → α → Prop) (x y : α) :
    (sort2_tail neg R x y).Perm [x, y] := by
  rw [Aux.sort2_tail_cases]; unfold sort2
  rw [List.perm_iff_count]; intro a
  by_cases hn : neg <;> by_cases h : R x y <;> simp [hn, h, List.count_cons] <;> omega

theorem _root_.Aux.sort3_tail_perm {α : Type} (neg : Prop) (R : α → α → Prop) (x y z : α) :
    (sort3_tail neg R x y z).Perm [x, y, z] := by
  rw [Aux.sort3_tail_cases]; unfold sort3
  rw [List.perm_iff_count]; intro a
  by_cases hn : neg <;> by_cases h1 : R x y <;> by_cases h2 : R y z <;> by_cases h3 : R x z <;>
    simp [hn, h1, h2, h3, List.count_cons] <;> omega

theorem _root_.Aux.mst_perm {α : Type} (R : α → α → Prop) :
    ∀ (n : Nat) (neg : Prop) (l : List α), (mergesortN_tail neg R n l).Perm (l.take n)
  | 0, neg, l => by simp [mergesortN_tail]
  | 1, neg, x :: _ => by simp [mergesortN_tail]
  | 1, neg, [] => by simp [mergesortN_tail]
  | 2, neg, x :: y :: _ => by simpa [mergesortN_tail] using Aux.sort2_tail_perm neg R x y
  | 2, neg, [x] => by simp [mergesortN_tail]
  | 2, neg, [] => by simp [mergesortN_tail]
  | 3, neg, x :: y :: z :: _ => by simpa [mergesortN_tail] using Aux.sort3_tail_perm neg R x y z
  | 3, neg, [x, y] => by simpa [mergesortN_tail] using Aux.sort2_tail_perm neg R x y
  | 3, neg, [x] => by simp [mergesortN_tail]
  | 3, neg, [] => by simp [mergesortN_tail]
  | k + 4, neg, l => by
      rw [mergesortN_tail, Aux.merge_tail_eq]
      simp only [List.append_nil]
      have hd : DIV2 (k + 4) < k + 4 := by simp only [DIV2]; omega
      have hd2 : k + 4 - DIV2 (k + 4) < k + 4 := by simp only [DIV2]; omega
      refine (List.reverse_perm _).trans ((Aux.merge_perm _ _ _).trans ?_)
      refine ((Aux.mst_perm R (DIV2 (k + 4)) (¬ neg) l).append
        (Aux.mst_perm R (k + 4 - DIV2 (k + 4)) (¬ neg) _)).trans ?_
      rw [← List.take_add]
      have : DIV2 (k + 4) + (k + 4 - DIV2 (k + 4)) = k + 4 := by simp only [DIV2]; omega
      rw [this]
termination_by n => n
decreasing_by all_goals (simp only [DIV2]; omega)

theorem _root_.Aux.sort2_tail_sorted {α : Type} (R : α → α → Prop) (hR : total R) (neg : Prop) (x y : α) :
    SORTED (fun a b => if neg then R b a else R a b) (sort2_tail neg R x y) := by
  rw [Aux.sort2_tail_cases]; unfold sort2
  have := hR x y
  by_cases hn : neg <;> by_cases h : R x y <;> simp_all [SORTED]

theorem _root_.Aux.sort3_tail_sorted {α : Type} (R : α → α → Prop) (hR : total R) (neg : Prop)
    (x y z : α) : SORTED (fun a b => if neg then R b a else R a b) (sort3_tail neg R x y z) := by
  rw [Aux.sort3_tail_cases]; unfold sort3
  have a1 := hR x y; have a2 := hR y z; have a3 := hR x z
  by_cases hn : neg <;> by_cases h1 : R x y <;> by_cases h2 : R y z <;> by_cases h3 : R x z <;>
    simp_all [SORTED]

theorem _root_.Aux.mst_sorted {α : Type} (R : α → α → Prop) (hR : total R) :
    ∀ (n : Nat) (neg : Prop) (l : List α),
      SORTED (fun a b => if neg then R b a else R a b) (mergesortN_tail neg R n l)
  | 0, neg, l => by simp [mergesortN_tail, SORTED]
  | 1, neg, x :: _ => by simp [mergesortN_tail, SORTED]
  | 1, neg, [] => by simp [mergesortN_tail, SORTED]
  | 2, neg, x :: y :: _ => by simpa [mergesortN_tail] using Aux.sort2_tail_sorted R hR neg x y
  | 2, neg, [x] => by simp [mergesortN_tail, SORTED]
  | 2, neg, [] => by simp [mergesortN_tail, SORTED]
  | 3, neg, x :: y :: z :: _ => by simpa [mergesortN_tail] using Aux.sort3_tail_sorted R hR neg x y z
  | 3, neg, [x, y] => by simpa [mergesortN_tail] using Aux.sort2_tail_sorted R hR neg x y
  | 3, neg, [x] => by simp [mergesortN_tail, SORTED]
  | 3, neg, [] => by simp [mergesortN_tail, SORTED]
  | k + 4, neg, l => by
      rw [mergesortN_tail, Aux.merge_tail_eq]
      simp only [List.append_nil]
      rw [Aux.SORTED_reverse]
      have hA := Aux.mst_sorted R hR (DIV2 (k + 4)) (¬ neg) l
      have hB := Aux.mst_sorted R hR (k + 4 - DIV2 (k + 4)) (¬ neg) (l.drop (DIV2 (k + 4)))
      have := Aux.merge_sorted (fun x y => R x y ≠ ¬ neg) _
        (by intro a b h; have := hR a b; by_cases hn : neg <;> simp_all)
        (by intro a b h; have := hR a b; by_cases hn : neg <;> simp_all)
        _ _ hA hB
      have hQ : (fun a b => (if neg then R a b else R b a)) =
          (fun a b => @ite _ (¬ neg) (Classical.propDecidable _) (R b a) (R a b)) := by
        funext a b; by_cases hn : neg <;> simp [hn]
      rw [hQ]
      exact this
termination_by n => n
decreasing_by all_goals (simp only [DIV2]; omega)

/- HOL4: Definition intersperse_def:
  intersperse _ []        = [] ∧
  intersperse _ [x]       = [x] ∧
  intersperse sep (x::xs) = x::sep::intersperse sep xs -/
def intersperse {α : Type} : α → List α → List α
  | _, [] => []
  | _, [x] => [x]
  | sep, x :: xs => x :: sep :: intersperse sep xs

/- HOL4: Theorem merge_tail_MEM:
  !negate R xs ys acc. MEM x (merge_tail negate R xs ys acc) = ((MEM x xs) \/ (MEM x ys) \/ (MEM x acc)) -/
theorem merge_tail_MEM {α : Type} (x : α) :
    ∀ (negate : Prop) (R : α → α → Prop) (xs ys acc : List α),
      MEM x (merge_tail negate R xs ys acc) ↔ (MEM x xs ∨ MEM x ys ∨ MEM x acc) := by
  intro negate R xs ys acc
  rw [Aux.merge_tail_eq]
  have := (Aux.merge_perm (fun x y => R x y ≠ negate) xs ys).mem_iff (a := x)
  simp only [MEM, List.mem_append, List.mem_reverse] at this ⊢
  rw [this]; simp [or_assoc]

/- HOL4: Theorem mergesortN_tail_MEM:
  !negate R length lst. (MEM x (mergesortN_tail negate R length lst) <=> MEM x (TAKE length lst)) -/
theorem mergesortN_tail_MEM {α : Type} (x : α) :
    ∀ (negate : Prop) (R : α → α → Prop) (length : Nat) (lst : List α),
      MEM x (mergesortN_tail negate R length lst) ↔ MEM x (TAKE length lst) := by
  intro negate R length lst
  exact (Aux.mst_perm R length negate lst).mem_iff

/- HOL4: Theorem sort3_tail_sort3:
  !negate R x y z. sort3_tail negate R x y z =
    (if negate then REVERSE(sort3 R x y z) else sort3 R x y z) -/
theorem sort3_tail_sort3 {α : Type} :
    ∀ (negate : Prop) (R : α → α → Prop) (x y z : α),
      sort3_tail negate R x y z = (if negate then REVERSE (sort3 R x y z) else sort3 R x y z) := by
  intro negate R x y z
  exact Aux.sort3_tail_cases negate R x y z

/- HOL4: Theorem sort2_tail_sort2:
  !negate R x y. sort2_tail negate R x y =
    (if negate then REVERSE(sort2 R x y) else sort2 R x y) -/
theorem sort2_tail_sort2 {α : Type} :
    ∀ (negate : Prop) (R : α → α → Prop) (x y : α),
      sort2_tail negate R x y = (if negate then REVERSE (sort2 R x y) else sort2 R x y) := by
  intro negate R x y
  exact Aux.sort2_tail_cases negate R x y

/- HOL4: Theorem mergetail_merge:
  !negate R xs ys acc.
     merge_tail negate R xs ys acc =
     (if negate then REVERSE (merge (\x y. ¬ R x y) xs ys) ++ acc
      else REVERSE (merge R xs ys) ++ acc) -/
theorem mergetail_merge {α : Type} :
    ∀ (negate : Prop) (R : α → α → Prop) (xs ys acc : List α),
      merge_tail negate R xs ys acc =
        (if negate then REVERSE (merge (fun x y => ¬ R x y) xs ys) ++ acc
         else REVERSE (merge R xs ys) ++ acc) := by
  intro negate R xs ys acc
  rw [Aux.merge_tail_eq]
  by_cases hn : negate
  · have : (fun x y => R x y ≠ negate) = (fun x y => ¬ R x y) := by
      funext a b; simp [hn]
    rw [if_pos hn, this]
  · have : (fun x y => R x y ≠ negate) = R := by
      funext a b; simp [hn]
    rw [if_neg hn, this]

/- HOL4: Theorem merge_tail_acc:
  ∀negate R xs ys acc acc'. merge_tail negate R xs ys (acc ++ acc')
    = (merge_tail negate R xs ys acc) ++ acc' -/
theorem merge_tail_acc {α : Type} :
    ∀ (negate : Prop) (R : α → α → Prop) (xs ys acc acc' : List α),
      merge_tail negate R xs ys (acc ++ acc') = merge_tail negate R xs ys acc ++ acc' := by
  intro negate R xs ys acc acc'
  simp [Aux.merge_tail_eq]

/- HOL4: Theorem mergesort_tail_MEM:
  ∀R l. MEM x (mergesort$mergesort_tail R l) ⇔ MEM x l -/
theorem mergesort_tail_MEM {α : Type} (x : α) :
    ∀ (R : α → α → Prop) (l : List α), MEM x (mergesort_tail R l) ↔ MEM x l := by
  intro R l
  have := (Aux.mst_perm R l.length False l).mem_iff (a := x)
  simpa [mergesort_tail] using this

/- HOL4: Theorem merge_tail_PERM:
  !negate R xs ys acc. PERM (xs++ys++acc) (merge_tail negate R xs ys acc) -/
theorem merge_tail_PERM {α : Type} :
    ∀ (negate : Prop) (R : α → α → Prop) (xs ys acc : List α),
      PERM (xs ++ ys ++ acc) (merge_tail negate R xs ys acc) := by
  intro negate R xs ys acc
  rw [Aux.PartB_PERM_iff, Aux.merge_tail_eq]
  exact (((List.reverse_perm _).trans (Aux.merge_perm _ xs ys)).append_right acc).symm

/- HOL4: Theorem sort2_tail_PERM:
  !neg R x y. PERM [x;y] (sort2_tail neg R x y) -/
theorem sort2_tail_PERM {α : Type} :
    ∀ (neg : Prop) (R : α → α → Prop) (x y : α), PERM [x, y] (sort2_tail neg R x y) := by
  intro neg R x y
  rw [Aux.PartB_PERM_iff]; exact (Aux.sort2_tail_perm neg R x y).symm

/- HOL4: Theorem sort3_tail_PERM:
  !neg R x y z. PERM [x;y;z] (sort3_tail neg R x y z) -/
theorem sort3_tail_PERM {α : Type} :
    ∀ (neg : Prop) (R : α → α → Prop) (x y z : α), PERM [x, y, z] (sort3_tail neg R x y z) := by
  intro neg R x y z
  rw [Aux.PartB_PERM_iff]; exact (Aux.sort3_tail_perm neg R x y z).symm

/- HOL4: Theorem mergesortN_tail_PERM:
  !neg R len l. PERM (TAKE len l) (mergesortN_tail neg R len l) -/
theorem mergesortN_tail_PERM {α : Type} :
    ∀ (neg : Prop) (R : α → α → Prop) (len : Nat) (l : List α),
      PERM (TAKE len l) (mergesortN_tail neg R len l) := by
  intro neg R len l
  rw [Aux.PartB_PERM_iff]; exact (Aux.mst_perm R len neg l).symm

/- HOL4: Definition sort_def:
  sort = mergesort$mergesort_tail -/
def sort {α : Type} : (α → α → Prop) → List α → List α := mergesort_tail

/- HOL4: Theorem sort_thm:
  !R l. sort R l = mergesort$mergesort_tail R l -/
theorem sort_thm {α : Type} :
    ∀ (R : α → α → Prop) (l : List α), sort R l = mergesort_tail R l := by
  intro R l; rfl

/- HOL4: Theorem sort_SORTED:
  !R L. transitive R ∧ total R ==> sorting$SORTED R (sort R L) -/
theorem sort_SORTED {α : Type} :
    ∀ (R : α → α → Prop) (L : List α), transitive R ∧ total R → SORTED R (sort R L) := by
  intro R L h
  have := Aux.mst_sorted R h.2 L.length False L
  simpa [sort, mergesort_tail] using this

/- HOL4: Theorem sort_MEM[simp]:
  !R L. MEM x (sort R L) ⇔ MEM x L -/
theorem sort_MEM {α : Type} (x : α) :
    ∀ (R : α → α → Prop) (L : List α), MEM x (sort R L) ↔ MEM x L := by
  intro R L
  exact mergesort_tail_MEM x R L

theorem _root_.Aux.sort_perm {α : Type} (R : α → α → Prop) (L : List α) : (sort R L).Perm L := by
  have := Aux.mst_perm R L.length False L
  simpa [sort, mergesort_tail] using this

/- HOL4: Theorem sort_PERM:
  !R L. sorting$PERM L (sort R L) -/
theorem sort_PERM {α : Type} :
    ∀ (R : α → α → Prop) (L : List α), PERM L (sort R L) := by
  intro R L
  rw [Aux.PartB_PERM_iff]; exact (Aux.sort_perm R L).symm

/- HOL4: Theorem sort_LENGTH[simp]:
  !R l. LENGTH (sort R l) = LENGTH l -/
theorem sort_LENGTH {α : Type} :
    ∀ (R : α → α → Prop) (l : List α), LENGTH (sort R l) = LENGTH l := by
  intro R l
  exact (Aux.sort_perm R l).length_eq

/- HOL4: Theorem sort_SORTS:
  !R. (transitive R /\ total R) ==> SORTS sort R -/
theorem sort_SORTS {α : Type} :
    ∀ (R : α → α → Prop), transitive R ∧ total R → SORTS sort R := by
  intro R h l
  exact ⟨sort_PERM R l, sort_SORTED R l h⟩

/- HOL4: Theorem sort_set[simp]:
  set (sort R ls) = set ls -/
theorem sort_set {α : Type} (R : α → α → Prop) (ls : List α) :
    LIST_TO_SET (sort R ls) = LIST_TO_SET ls := by
  funext y
  simp only [LIST_TO_SET]
  exact propext (sort_MEM y R ls)

/- HOL4: Definition getItem_def:
  (getItem [] = NONE) /\
  (getItem (h::t) = SOME(h, t)) -/
def getItem {α : Type} : List α → Option (α × List α)
  | [] => none
  | h :: t => some (h, t)

/- HOL4: Definition nth_def:
  nth l i = EL i l -/
def nth {α : Type} [Nonempty α] (l : List α) (i : Nat) : α := EL i l

/- HOL4: Definition take_def:
  take l i = TAKE i l -/
def take {α : Type} (l : List α) (i : Nat) : List α := TAKE i l

/- HOL4: Definition drop_def:
  drop l i = DROP i l -/
def drop {α : Type} (l : List α) (i : Nat) : List α := DROP i l

/- HOL4: Definition takeUntil_def:
  (takeUntil p [] = []) /\
  (takeUntil p (x::xs) = if p x then [] else x :: takeUntil p xs) -/
def takeUntil {α : Type} (p : α → Prop) : List α → List α
  | [] => []
  | x :: xs => if p x then [] else x :: takeUntil p xs

/- HOL4: Definition dropUntil_def:
  (dropUntil p [] = []) /\
  (dropUntil p (x::xs) = if p x then x::xs else dropUntil p xs) -/
def dropUntil {α : Type} (p : α → Prop) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: xs else dropUntil p xs

/- HOL4: Definition mapi_def:
  (mapi f (n: num) [] = []) /\
  (mapi f n (h::t) = (let y = f n h in (y::(mapi f (n + 1) t)))) -/
def mapi {α β : Type} (f : Nat → α → β) : Nat → List α → List β
  | _, [] => []
  | n, h :: t => let y := f n h; y :: mapi f (n + 1) t

/- HOL4: Theorem MAPI_thm_gen[local]:
  ∀f l x. MAPi (\a. f (a + x)) l = mapi f x l -/
theorem MAPI_thm_gen {α β : Type} :
    ∀ (f : Nat → α → β) (l : List α) (x : Nat), MAPi (fun a => f (a + x)) l = mapi f x l := by
  intro f l
  induction l generalizing f with
  | nil => intro x; simp [MAPi, mapi]
  | cons h t ih =>
    intro x
    simp only [MAPi, mapi, Nat.zero_add]
    have : (fun n => f (n + 1 + x)) = (fun n => f (n + (x + 1))) := by
      funext n; rw [Nat.add_assoc, Nat.add_comm 1 x]
    rw [this, ih f (x + 1)]

/- HOL4: Theorem MAPI_thm:
   !f l. MAPi f l = mapi f 0 l -/
theorem MAPI_thm {α β : Type} :
    ∀ (f : Nat → α → β) (l : List α), MAPi f l = mapi f 0 l := by
  intro f l
  have := MAPI_thm_gen f l 0
  simpa using this

/- HOL4: Theorem mapPartial_thm:
   !f l. mapPartial f l = MAP THE (FILTER IS_SOME (MAP f l)) -/
theorem mapPartial_thm {α β : Type} [Nonempty β] :
    ∀ (f : α → Option β) (l : List α), mapPartial f l = MAP THE (FILTER IS_SOME (MAP f l)) := by
  intro f l
  induction l with
  | nil => simp [mapPartial, FILTER]
  | cons h t ih =>
    simp only [mapPartial, List.map_cons, FILTER]
    cases hf : f h with
    | none => simp [IS_SOME, ih]
    | some y => simp [IS_SOME, THE, ih]

theorem _root_.Aux.index_find_snd {α : Type} (f : α → Prop) :
    ∀ (l : List α) (x y : Nat),
      OPTION_MAP Prod.snd (INDEX_FIND x f l) = OPTION_MAP Prod.snd (INDEX_FIND y f l)
  | [], x, y => by simp [INDEX_FIND]
  | h :: t, x, y => by
    simp only [INDEX_FIND]
    by_cases hf : f h
    · simp [hf, OPTION_MAP]
    · simp only [hf, if_false]; exact Aux.index_find_snd f t (x + 1) (y + 1)

/- HOL4: Theorem index_find_thm:
   !x y. OPTION_MAP SND (INDEX_FIND x f l) = OPTION_MAP SND (INDEX_FIND y f l) -/
theorem index_find_thm {α : Type} (f : α → Prop) (l : List α) :
    ∀ (x y : Nat), OPTION_MAP Prod.snd (INDEX_FIND x f l) = OPTION_MAP Prod.snd (INDEX_FIND y f l) := by
  exact Aux.index_find_snd f l

/- HOL4: Theorem FIND_thm:
   (FIND f [] = NONE) ∧
   (∀h t. FIND f (h::t) = if f h then SOME h else FIND f t) -/
theorem FIND_thm {α : Type} (f : α → Prop) :
    FIND f [] = none ∧ (∀ (h : α) (t : List α), FIND f (h :: t) = if f h then some h else FIND f t) := by
  refine ⟨by simp [FIND, INDEX_FIND, OPTION_MAP], ?_⟩
  intro h t
  simp only [FIND, INDEX_FIND]
  by_cases hf : f h
  · simp [hf, OPTION_MAP]
  · simp only [hf, if_false]; exact Aux.index_find_snd f t 1 0

/- HOL4: Definition partition_aux_def:
  (partition_aux f [] pos neg =
    (REVERSE pos, REVERSE neg)) /\
    (partition_aux f (h::t) pos neg = if f h then partition_aux f t (h::pos) neg
      else partition_aux f t pos (h::neg)) -/
def partition_aux {α : Type} (f : α → Prop) : List α → List α → List α → List α × List α
  | [], pos, neg => (REVERSE pos, REVERSE neg)
  | h :: t, pos, neg => if f h then partition_aux f t (h :: pos) neg else partition_aux f t pos (h :: neg)

/- HOL4: Definition partition_def:
  partition (f : 'a -> bool) l = partition_aux f l [] [] -/
def partition {α : Type} (f : α → Prop) (l : List α) : List α × List α := partition_aux f l [] []

/- HOL4: Theorem partition_aux_thm[local]:
  ∀f l l1 l2.
    partition_aux f l l1 l2 =
    (REVERSE l1++(FILTER f l), REVERSE l2++(FILTER ($~ o f) l)) -/
theorem partition_aux_thm {α : Type} :
    ∀ (f : α → Prop) (l l1 l2 : List α),
      partition_aux f l l1 l2 = (REVERSE l1 ++ FILTER f l, REVERSE l2 ++ FILTER (Not ∘ f) l) := by
  intro f l
  induction l with
  | nil => intro l1 l2; simp [partition_aux, FILTER]
  | cons h t ih =>
    intro l1 l2
    by_cases hf : f h
    · simp [partition_aux, FILTER, hf, ih]
    · simp [partition_aux, FILTER, hf, ih]

/- HOL4: Theorem partition_pos_thm:
   !f l. FST (partition f l) = FILTER f l -/
theorem partition_pos_thm {α : Type} :
    ∀ (f : α → Prop) (l : List α), (partition f l).1 = FILTER f l := by
  intro f l; simp [partition, partition_aux_thm]

/- HOL4: Theorem partition_neg_thm:
   !f l. SND (partition f l) = FILTER ($~ o f) l -/
theorem partition_neg_thm {α : Type} :
    ∀ (f : α → Prop) (l : List α), (partition f l).2 = FILTER (Not ∘ f) l := by
  intro f l; simp only [partition, partition_aux_thm]; simp

/- HOL4: Definition foldl_def:
  (foldl f e [] = e) /\
  (foldl f e (h::t) = foldl f (f h e) t) -/
def foldl {α β : Type} (f : α → β → β) : β → List α → β
  | e, [] => e
  | e, h :: t => foldl f (f h e) t

/- HOL4: Definition foldli_aux_def:
  (foldli_aux f e n [] = e) /\
  (foldli_aux f e n (h::t) = foldli_aux f (f n h e) (SUC n) t) -/
def foldli_aux {α β : Type} (f : Nat → α → β → β) : β → Nat → List α → β
  | e, _, [] => e
  | e, n, h :: t => foldli_aux f (f n h e) (n + 1) t

/- HOL4: Definition foldli_def:
  foldli f e l = foldli_aux f e 0 l -/
def foldli {α β : Type} (f : Nat → α → β → β) (e : β) (l : List α) : β := foldli_aux f e 0 l

/- HOL4: Theorem foldli_aux_thm[local]:
  ∀l f e n.  foldli_aux f e n l = FOLDRi (\n'. f (LENGTH l + n - (SUC n'))) e (REVERSE l) -/
theorem foldli_aux_thm {α β : Type} :
    ∀ (l : List α) (f : Nat → α → β → β) (e : β) (n : Nat),
      foldli_aux f e n l = FOLDRi (fun n' => f (LENGTH l + n - (n' + 1))) e (REVERSE l) := by
  intro l
  induction l with
  | nil => intro f e n; simp [foldli_aux, FOLDRi]
  | cons h t ih =>
    intro f e n
    simp only [foldli_aux, ih, List.reverse_cons, LENGTH, List.length_cons]
    rw [Aux.FOLDRi_snoc]
    simp only [List.length_reverse]
    have h1 : t.length + 1 + n - (t.length + 1) = n := by omega
    rw [h1]
    have h2 : (fun n' => f (t.length + 1 + n - (n' + 1))) = (fun n' => f (t.length + (n + 1) - (n' + 1))) := by
      funext n'; congr 1; omega
    rw [h2]

/- HOL4: Theorem foldl_intro:
  ∀xs x f. FOLDL f x xs = foldl (λx acc. f acc x) x xs -/
theorem foldl_intro {α β : Type} :
    ∀ (xs : List α) (x : β) (f : β → α → β), FOLDL f x xs = foldl (fun x acc => f acc x) x xs := by
  intro xs
  induction xs with
  | nil => intro x f; simp [foldl]
  | cons h t ih => intro x f; simp [foldl, ih]

/- HOL4: Theorem foldli_thm:
   !f e l. foldli f e l = FOLDRi (\n. f (LENGTH l - (SUC n))) e (REVERSE l) -/
theorem foldli_thm {α β : Type} :
    ∀ (f : Nat → α → β → β) (e : β) (l : List α),
      foldli f e l = FOLDRi (fun n => f (LENGTH l - (n + 1))) e (REVERSE l) := by
  intro f e l
  simp only [foldli, foldli_aux_thm, Nat.add_zero]

/- HOL4: Definition tabulate_aux_def:
  tabulate_aux n m f acc =
    let b = (n >= m) in
    if b then REVERSE acc
    else
      let v = f n in
      let n = n+1n in
      let acc = v::acc in
      tabulate_aux n m f acc -/
def tabulate_aux {α : Type} (n m : Nat) (f : Nat → α) (acc : List α) : List α :=
  if h : n ≥ m then REVERSE acc
  else
    let v := f n
    tabulate_aux (n + 1) m f (v :: acc)
termination_by m - n
decreasing_by omega

/- HOL4: Definition tabulate_def:
  tabulate n f = let l = [] in tabulate_aux 0 n f l -/
def tabulate {α : Type} (n : Nat) (f : Nat → α) : List α := let l := []; tabulate_aux 0 n f l

/- HOL4: Theorem tabulate_aux_GENLIST:
   ∀n m f acc. tabulate_aux n m f acc = REVERSE acc ++ GENLIST (f o FUNPOW SUC n) (m-n) -/
theorem tabulate_aux_GENLIST {α : Type} :
    ∀ (n m : Nat) (f : Nat → α) (acc : List α),
      tabulate_aux n m f acc = REVERSE acc ++ GENLIST (f ∘ FUNPOW Nat.succ n) (m - n) := by
  intro n m f acc
  induction h : m - n generalizing n acc with
  | zero =>
    rw [tabulate_aux, dif_pos (by omega)]
    simp [GENLIST]
  | succ k ih =>
    rw [tabulate_aux, dif_neg (by omega)]
    simp only
    rw [ih (n + 1) (f n :: acc) (by omega)]
    simp only [Aux.PartB_GENLIST_eq, List.range_succ_eq_map, List.map_cons, List.map_map, REVERSE,
      List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 2
    all_goals simp [Aux.FUNPOW_succ]

/- HOL4: Theorem tabulate_GENLIST:
   !n. tabulate n f = GENLIST f n -/
theorem tabulate_GENLIST {α : Type} (f : Nat → α) :
    ∀ (n : Nat), tabulate n f = GENLIST f n := by
  intro n
  simp only [tabulate, tabulate_aux_GENLIST]
  simp [FUNPOW, Function.comp_def]

/- HOL4: Definition collate_def:
  (collate f [] [] = EQUAL) /\
  (collate f [] (h::t) = LESS) /\
  (collate f (h::t) [] = GREATER) /\
  (collate f (h1::t1) (h2::t2) =
    if f h1 h2 = EQUAL
      then collate f t1 t2
    else f h1 h2) -/
def collate {α β : Type} (f : α → β → ordering) : List α → List β → ordering
  | [], [] => .EQUAL
  | [], _ :: _ => .LESS
  | _ :: _, [] => .GREATER
  | h1 :: t1, h2 :: t2 => if f h1 h2 = .EQUAL then collate f t1 t2 else f h1 h2

/- HOL4: Theorem collate_equal_thm:
   !l. (!x. MEM x l ==> (f x x = EQUAL)) ==> (collate f l l = EQUAL) -/
theorem collate_equal_thm {α : Type} (f : α → α → ordering) :
    ∀ (l : List α), (∀ x, MEM x l → f x x = .EQUAL) → collate f l l = .EQUAL := by
  intro l
  induction l with
  | nil => intro _; simp [collate]
  | cons h t ih =>
    intro hm
    have h1 : f h h = .EQUAL := hm h (by simp [MEM])
    simp only [collate, h1, if_true]
    exact ih (fun x hx => hm x (by simp [MEM] at hx ⊢; exact Or.inr hx))

/- HOL4: Theorem collate_short_thm:
   !f l1 l2. (!x. f x x = EQUAL) ∧ (l1 ≠ l2) /\ (l1 ≼ l2) ==>
        (collate f l1 l2 = LESS) -/
theorem collate_short_thm {α : Type} :
    ∀ (f : α → α → ordering) (l1 l2 : List α),
      (∀ x, f x x = .EQUAL) ∧ l1 ≠ l2 ∧ isPREFIX l1 l2 → collate f l1 l2 = .LESS := by
  intro f l1
  induction l1 with
  | nil => intro l2 h; cases l2 with
    | nil => exact absurd rfl h.2.1
    | cons _ _ => simp [collate]
  | cons a t ih => intro l2 h; cases l2 with
    | nil => simp [isPREFIX] at h
    | cons b t' =>
      obtain ⟨hf, hne, hp⟩ := h
      simp only [isPREFIX] at hp
      obtain ⟨rfl, hp⟩ := hp
      simp only [collate, hf, if_true]
      exact ih t' ⟨hf, fun e => hne (by rw [e]), hp⟩

/- HOL4: Theorem collate_long_thm:
   !f l1 l2. (!x. f x x = EQUAL) ∧ (l1 ≠ l2) /\ (l2 ≼ l1) ==>
        (collate f l1 l2 = GREATER) -/
theorem collate_long_thm {α : Type} :
    ∀ (f : α → α → ordering) (l1 l2 : List α),
      (∀ x, f x x = .EQUAL) ∧ l1 ≠ l2 ∧ isPREFIX l2 l1 → collate f l1 l2 = .GREATER := by
  intro f l1
  induction l1 with
  | nil => intro l2 h; cases l2 with
    | nil => exact absurd rfl h.2.1
    | cons _ _ => simp [isPREFIX] at h
  | cons a t ih => intro l2 h; cases l2 with
    | nil => simp [collate]
    | cons b t' =>
      obtain ⟨hf, hne, hp⟩ := h
      simp only [isPREFIX] at hp
      obtain ⟨rfl, hp⟩ := hp
      simp only [collate, hf, if_true]
      exact ih t' ⟨hf, fun e => hne (by rw [e]), hp⟩

/- HOL4: Definition cpn_to_reln_def:
  cpn_to_reln f x1 x2 = (f x1 x2 = LESS) -/
def cpn_to_reln {α β : Type} (f : α → β → ordering) (x1 : α) (x2 : β) : Prop := f x1 x2 = .LESS

/- HOL4: Theorem collate_cpn_reln_thm:
   !f l1 l2. (!x1 x2. (f x1 x2 = EQUAL) <=>
    (x1 = x2)) ==> (cpn_to_reln (collate f) l1 l2 = LLEX (cpn_to_reln f) l1 l2) -/
theorem collate_cpn_reln_thm {α : Type} :
    ∀ (f : α → α → ordering) (l1 l2 : List α),
      (∀ x1 x2, f x1 x2 = .EQUAL ↔ x1 = x2) →
        (cpn_to_reln (collate f) l1 l2 ↔ LLEX (cpn_to_reln f) l1 l2) := by
  intro f l1
  induction l1 with
  | nil => intro l2 hf; cases l2 <;> simp [cpn_to_reln, collate, LLEX]
  | cons a t ih =>
    intro l2 hf; cases l2 with
    | nil => simp [cpn_to_reln, collate, LLEX]
    | cons b t' =>
      have ih' := ih t' hf
      simp only [cpn_to_reln] at ih' ⊢
      simp only [collate, LLEX, cpn_to_reln]
      have hc : ∀ o : ordering, o = .LESS ∨ o = .EQUAL ∨ o = .GREATER := by
        intro o; cases o <;> simp
      rcases hc (f a b) with hab | hab | hab
      · simp [hab]
      · have : a = b := (hf a b).1 hab
        subst this
        simp [hab, ih']
      · have : a ≠ b := fun e => by rw [(hf a b).2 e] at hab; cases hab
        simp [hab, this]

/- HOL4: Definition LENGTH_AUX_def:
  (LENGTH_AUX [] n = (n:num)) /\
  (LENGTH_AUX (x::xs) n = LENGTH_AUX xs (n+1)) -/
def LENGTH_AUX {α : Type} : List α → Nat → Nat
  | [], n => n
  | _ :: xs, n => LENGTH_AUX xs (n + 1)

/- HOL4: Theorem LENGTH_AUX_THM (derived; stored statement):
  ⊢ LENGTH xs = LENGTH_AUX xs 0 -/
theorem _root_.Aux.LENGTH_AUX_eq {α : Type} : ∀ (xs : List α) (n : Nat), LENGTH_AUX xs n = xs.length + n
  | [], n => by simp [LENGTH_AUX]
  | _ :: t, n => by simp [LENGTH_AUX, Aux.LENGTH_AUX_eq t]; omega

theorem LENGTH_AUX_THM {α : Type} (xs : List α) : LENGTH xs = LENGTH_AUX xs 0 := by
  simp [Aux.LENGTH_AUX_eq]

/- HOL4: Theorem list_compare_def = ternaryComparisonsTheory.list_compare_def (stored statement):
  ⊢ (∀cmp. list_cmp cmp [] [] = Equal) ∧ (∀v9 v8 cmp. list_cmp cmp [] (v8::v9) = Less) ∧
    (∀v5 v4 cmp. list_cmp cmp (v4::v5) [] = Greater) ∧
    ∀y x l2 l1 cmp.
      list_cmp cmp (x::l1) (y::l2) = case cmp x y of Less => Less | Equal => list_cmp cmp l1 l2 | Greater => Greater
  Lean: HOL4's list_compare has type ('a -> 'b -> ordering) -> 'a list -> 'b list -> ordering;
  `HOL.list_compare` has the same two element types. -/
theorem list_compare_def {α β : Type} :
    (∀ (cmp : α → β → ordering), list_compare cmp ([] : List α) ([] : List β) = .EQUAL) ∧
    (∀ (v9 : List β) (v8 : β) (cmp : α → β → ordering), list_compare cmp ([] : List α) (v8 :: v9) = .LESS) ∧
    (∀ (v5 : List α) (v4 : α) (cmp : α → β → ordering), list_compare cmp (v4 :: v5) ([] : List β) = .GREATER) ∧
    (∀ (y : β) (x : α) (l2 : List β) (l1 : List α) (cmp : α → β → ordering),
      list_compare cmp (x :: l1) (y :: l2) =
        match cmp x y with
        | .LESS => .LESS
        | .EQUAL => list_compare cmp l1 l2
        | .GREATER => .GREATER) := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro y x l2 l1 cmp
  simp only [list_compare]
  split <;> rename_i h <;> simp [h]

/- HOL4: Definition map_rev'_def:
  map_rev' f [] acc = acc ∧
  map_rev' f (x :: xs) acc = map_rev' f xs (f x :: acc) -/
def map_rev' {α β : Type} (f : α → β) : List α → List β → List β
  | [], acc => acc
  | x :: xs, acc => map_rev' f xs (f x :: acc)

/- HOL4: Definition map_rev_def:
  map_rev f xs = map_rev' f xs [] -/
def map_rev {α β : Type} (f : α → β) (xs : List α) : List β := map_rev' f xs []

theorem _root_.Aux.map_rev'_eq {α β : Type} (f : α → β) :
    ∀ (xs : List α) (acc : List β), map_rev' f xs acc = (xs.map f).reverse ++ acc
  | [], acc => by simp [map_rev']
  | x :: t, acc => by simp [map_rev', Aux.map_rev'_eq f t]

/- HOL4: Theorem map_rev'_lemma[local]:
  ∀acc. map_rev' f xs acc = (map_rev' f xs []) ⧺ acc -/
theorem map_rev'_lemma {α β : Type} (f : α → β) (xs : List α) :
    ∀ (acc : List β), map_rev' f xs acc = map_rev' f xs [] ++ acc := by
  intro acc; rw [Aux.map_rev'_eq, Aux.map_rev'_eq]; simp

/- HOL4: Theorem map_rev_thm:
  map_rev f xs = REVERSE (MAP f xs) -/
theorem map_rev_thm {α β : Type} (f : α → β) (xs : List α) :
    map_rev f xs = REVERSE (MAP f xs) := by
  simp [map_rev, Aux.map_rev'_eq]

/- HOL4: Definition filter_rev'_def:
  filter_rev' P [] acc = acc ∧
  filter_rev' P (h::t) acc = if P h then filter_rev' P t (h::acc) else filter_rev' P t acc -/
def filter_rev' {α : Type} (P : α → Prop) : List α → List α → List α
  | [], acc => acc
  | h :: t, acc => if P h then filter_rev' P t (h :: acc) else filter_rev' P t acc

/- HOL4: Definition filter_rev_def:
  filter_rev P xs = filter_rev' P xs [] -/
def filter_rev {α : Type} (P : α → Prop) (xs : List α) : List α := filter_rev' P xs []

theorem _root_.Aux.filter_rev'_eq {α : Type} (P : α → Prop) :
    ∀ (xs acc : List α), filter_rev' P xs acc = (FILTER P xs).reverse ++ acc
  | [], acc => by simp [filter_rev', FILTER]
  | x :: t, acc => by
    by_cases h : P x
    · simp [filter_rev', FILTER, h, Aux.filter_rev'_eq P t]
    · simp [filter_rev', FILTER, h, Aux.filter_rev'_eq P t]

/- HOL4: Theorem filter_rev'_lemma[local]:
  ∀acc. filter_rev' P xs acc = (filter_rev' P xs []) ⧺ acc -/
theorem filter_rev'_lemma {α : Type} (P : α → Prop) (xs : List α) :
    ∀ (acc : List α), filter_rev' P xs acc = filter_rev' P xs [] ++ acc := by
  intro acc; rw [Aux.filter_rev'_eq, Aux.filter_rev'_eq]; simp

/- HOL4: Theorem filter_rev_thm:
  filter_rev f xs = REVERSE (FILTER f xs) -/
theorem filter_rev_thm {α : Type} (f : α → Prop) (xs : List α) :
    filter_rev f xs = REVERSE (FILTER f xs) := by
  simp [filter_rev, Aux.filter_rev'_eq]

/- HOL4: Definition flat_rev'_def:
  flat_rev' [] acc = acc ∧
  flat_rev' (x::xs) acc = flat_rev' xs (REV x acc) -/
def flat_rev' {α : Type} : List (List α) → List α → List α
  | [], acc => acc
  | x :: xs, acc => flat_rev' xs (REV x acc)

/- HOL4: Definition flat_rev_def:
  flat_rev xs = flat_rev' xs [] -/
def flat_rev {α : Type} (xs : List (List α)) : List α := flat_rev' xs []

theorem _root_.Aux.flat_rev'_eq {α : Type} :
    ∀ (xs : List (List α)) (acc : List α), flat_rev' xs acc = (FLAT xs).reverse ++ acc
  | [], acc => by simp [flat_rev', FLAT]
  | x :: t, acc => by simp [flat_rev', FLAT, Aux.flat_rev'_eq t, Aux.PartB_REV_eq]

/- HOL4: Theorem flat_rev'_lemma[local]:
  ∀acc. flat_rev' l acc = (flat_rev' l []) ⧺ acc -/
theorem flat_rev'_lemma {α : Type} (l : List (List α)) :
    ∀ (acc : List α), flat_rev' l acc = flat_rev' l [] ++ acc := by
  intro acc; rw [Aux.flat_rev'_eq, Aux.flat_rev'_eq]; simp

/- HOL4: Theorem flat_rev_thm:
  flat_rev xs = REVERSE (FLAT xs) -/
theorem flat_rev_thm {α : Type} (xs : List (List α)) :
    flat_rev xs = REVERSE (FLAT xs) := by
  simp [flat_rev, Aux.flat_rev'_eq]

end mllist

end
