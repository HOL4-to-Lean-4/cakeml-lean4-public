import CakeML.Hol4.Facts
open scoped Hol4
/-! More of HOL4's facts about lists, sorted lists and association lists, under HOL4's names. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open HOL Hol4Base
namespace Hol4Facts
theorem SNOC_APP {α : Type} (x : α) (l : List α) : SNOC x l = l ++ [x] := by
  induction l with | nil => rfl | cons a l ih => simp [SNOC, ih]
theorem ALL_DISTINCT_APPEND {α : Type} (l1 l2 : List α) : ALL_DISTINCT (l1 ++ l2) = (ALL_DISTINCT l1 ∧ ALL_DISTINCT l2 ∧ ∀ e, MEM e l1 → ¬MEM e l2) := by
  induction l1 with
  | nil => simp [ALL_DISTINCT]
  | cons a l ih => simp only [List.cons_append, ALL_DISTINCT, ih, List.mem_append, List.mem_cons]; exact propext ⟨fun ⟨h, a1, a2, a3⟩ => ⟨⟨fun k => h (.inl k), a1⟩, a2, fun e k => k.elim (fun k => k ▸ fun q => h (.inr q)) (a3 e)⟩, fun ⟨⟨h, a1⟩, a2, a3⟩ => ⟨fun k => k.elim h (a3 a (.inl rfl)), a1, a2, fun e k => a3 e (.inr k)⟩⟩
theorem ALL_DISTINCT_REVERSE {α : Type} (l : List α) : ALL_DISTINCT (REVERSE l) = ALL_DISTINCT l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [REVERSE, List.reverse_cons, ALL_DISTINCT_APPEND, ALL_DISTINCT] at *; rw [ih]; exact propext ⟨fun ⟨a1, _, a3⟩ => ⟨fun k => a3 a (List.mem_reverse.mpr k) (.head _), a1⟩, fun ⟨h, a1⟩ => ⟨a1, ⟨by simp, trivial⟩, fun e k q => by simp at q k; exact h (q ▸ k)⟩⟩
theorem ALL_DISTINCT_MAP_INJ {α β : Type} (ls : List α) (f : α → β) : (∀ x y, MEM x ls ∧ MEM y ls ∧ f x = f y → x = y) ∧ ALL_DISTINCT ls → ALL_DISTINCT (MAP f ls) := by
  induction ls with
  | nil => intro _; trivial
  | cons a l ih =>
    rintro ⟨h, k, d⟩
    refine ⟨fun q => ?_, ih ⟨fun x y ⟨a1, a2, a3⟩ => h x y ⟨.tail _ a1, .tail _ a2, a3⟩, d⟩⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp q; exact k (h b a ⟨.tail _ hb, .head _, e⟩ ▸ hb)
theorem ALL_DISTINCT_GENLIST {α : Type} (f : Nat → α) (n : Nat) : ALL_DISTINCT (GENLIST f n) = ∀ m1 m2, m1 < n ∧ m2 < n ∧ f m1 = f m2 → m1 = m2 := by
  have mem : ∀ n x, x ∈ GENLIST f n ↔ ∃ m, m < n ∧ x = f m := by
    intro n x; induction n with
    | zero => simp [GENLIST]
    | succ n ih => simp only [GENLIST, SNOC_APP, List.mem_append, ih, List.mem_singleton]; exact ⟨fun h => h.elim (fun ⟨m, a, b⟩ => ⟨m, by omega, b⟩) fun h => ⟨n, by omega, h⟩, fun ⟨m, a, b⟩ => if e : m = n then .inr (e ▸ b) else .inl ⟨m, by omega, b⟩⟩
  induction n with
  | zero => simp [GENLIST, ALL_DISTINCT]
  | succ n ih =>
    simp only [GENLIST, SNOC_APP, ALL_DISTINCT_APPEND, ih, ALL_DISTINCT, mem, List.mem_singleton]
    refine propext ⟨fun ⟨a1, _, a3⟩ m1 m2 ⟨h1, h2, h3⟩ => ?_, fun h => ⟨fun m1 m2 ⟨a, b, c⟩ => h m1 m2 ⟨by omega, by omega, c⟩, ⟨by simp, trivial⟩, fun e ⟨m, a, b⟩ q => ?_⟩⟩
    · by_cases e1 : m1 = n
      · by_cases e2 : m2 = n
        · omega
        · exact (a3 _ ⟨m2, by omega, rfl⟩ (by rw [← h3, e1])).elim
      · by_cases e2 : m2 = n
        · exact (a3 _ ⟨m1, by omega, rfl⟩ (by rw [h3, e2])).elim
        · exact a1 m1 m2 ⟨by omega, by omega, h3⟩
    · have := h m n ⟨by omega, by omega, by rw [← b, q]⟩; omega
theorem SORTED_TL {α : Type} (R : α → α → Prop) (x : α) (xs : List α) : SORTED R (x :: xs) → SORTED R xs := by
  cases xs with | nil => intro _; trivial | cons y t => exact fun h => h.2
theorem SORTED_EQ {α : Type} (R : α → α → Prop) (L : List α) (x : α) : transitive R → SORTED R (x :: L) = (SORTED R L ∧ ∀ y, MEM y L → R x y) := by
  intro t; induction L generalizing x with
  | nil => simp [SORTED]
  | cons z L ih => 
    refine propext ⟨fun h => ⟨h.2, fun y k => ?_⟩, fun h => ⟨h.2 z (.head _), h.1⟩⟩
    cases k with
    | head => exact h.1
    | tail _ k => exact t _ _ _ h.1 (((ih z).mp h.2).2 y k)
theorem greater_sorted_eq (x : Nat) (L : List Nat) : SORTED (fun x y => x > y) (x :: L) = (SORTED (fun x y => x > y) L ∧ ∀ y, MEM y L → y < x) :=
  SORTED_EQ _ L x fun _ _ _ h k => Nat.lt_trans k h
theorem SORTED_APPEND_GEN {α : Type} [Nonempty α] (R : α → α → Prop) (L1 L2 : List α) : SORTED R (L1 ++ L2) = (SORTED R L1 ∧ SORTED R L2 ∧ (L1 = [] ∨ L2 = [] ∨ R (LAST L1) (HD L2))) := by
  induction L1 with
  | nil => simp [SORTED]
  | cons a l ih => cases l with
    | nil => cases L2 with | nil => simp [SORTED] | cons b m => simp [SORTED, LAST, HD, and_comm]
    | cons b l => simp only [List.cons_append, SORTED] at *; rw [ih]; simp [LAST, and_assoc]
theorem MONO_EVERY {α : Type} (P Q : α → Prop) (l : List α) : (∀ x, P x → Q x) → EVERY P l → EVERY Q l := by
  intro h; induction l with | nil => exact id | cons a l ih => exact fun ⟨a, b⟩ => ⟨h _ a, ih b⟩
theorem EVERY_REVERSE {α : Type} (P : α → Prop) (l : List α) : EVERY P (REVERSE l) = EVERY P l := by
  have app : ∀ a b : List α, EVERY P (a ++ b) = (EVERY P a ∧ EVERY P b) := by
    intro a b; induction a with | nil => simp [EVERY] | cons x a ih => simp [EVERY, ih, and_assoc]
  induction l with | nil => rfl | cons a l ih => simp only [REVERSE, List.reverse_cons, app, EVERY] at *; rw [ih]; simp [and_comm]
theorem MAP_CONG {α β : Type} (l1 l2 : List α) (f f' : α → β) : l1 = l2 ∧ (∀ x, MEM x l2 → f x = f' x) → MAP f l1 = MAP f' l2 := by
  rintro ⟨rfl, h⟩; exact List.map_congr_left h
theorem MAP_REVERSE {α β : Type} (f : α → β) (l : List α) : MAP f (REVERSE l) = REVERSE (MAP f l) := List.map_reverse
theorem DROP_LENGTH_APPEND {α : Type} (l1 l2 : List α) : DROP (LENGTH l1) (l1 ++ l2) = l2 := List.drop_left
theorem LIST_TO_SET_FLAT {α : Type} (ls : List (List α)) : LIST_TO_SET (FLAT ls) = BIGUNION (LIST_TO_SET (MAP LIST_TO_SET ls)) := by
  funext x; induction ls with
  | nil => simp [FLAT, LIST_TO_SET, BIGUNION, IN]
  | cons a l ih => simp only [FLAT, LIST_TO_SET, BIGUNION, IN, List.mem_append, List.map_cons, List.mem_cons, eq_iff_iff] at *; exact ⟨fun h => h.elim (fun h => ⟨_, .inl rfl, h⟩) fun h => let ⟨s, a, b⟩ := ih.mp h; ⟨s, .inr a, b⟩, fun ⟨s, a, b⟩ => a.elim (fun a => .inl (by rw [a] at b; exact b)) fun a => .inr (ih.mpr ⟨s, a, b⟩)⟩
theorem LIST_TO_SET_FILTER {α : Type} (P : α → Prop) (l : List α) : LIST_TO_SET (FILTER P l) = INTER (fun x => P x) (LIST_TO_SET l) := by
  funext x; induction l with
  | nil => simp [FILTER, LIST_TO_SET, INTER, IN]
  | cons a l ih => simp only [FILTER, LIST_TO_SET, INTER, IN, eq_iff_iff] at *; by_cases h : P a <;> simp only [h, if_true, if_false, List.mem_cons, ih] <;> constructor <;> (try rintro (rfl | ⟨a, b⟩)) <;> (try rintro ⟨a, rfl | b⟩) <;> simp_all
theorem PAIR_MAP_THM {α β γ δ : Type} (f : α → γ) (g : β → δ) (x : α) (y : β) : PAIR_MAP f g (x, y) = (f x, g y) := rfl
theorem ALOOKUP_NONE {α β : Type} (l : List (α × β)) (x : α) : (ALOOKUP l x = none) = ¬MEM x (MAP Prod.fst l) := by
  induction l with
  | nil => simp [ALOOKUP]
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [ALOOKUP, List.map_cons, List.mem_cons, not_or, ← ih]
    by_cases h : a = x
    · simp [h]
    · simp [h, fun q : x = a => h q.symm]; exact fun _ q => h q.symm
theorem ALOOKUP_APPEND {α β : Type} (l1 l2 : List (α × β)) (k : α) : ALOOKUP (l1 ++ l2) k = (match ALOOKUP l1 k with | none => ALOOKUP l2 k | some v => some v) := by
  induction l1 with
  | nil => rfl
  | cons p l ih => obtain ⟨a, b⟩ := p; simp only [List.cons_append, ALOOKUP]; split <;> simp_all
theorem UNZIP_MAP {α β : Type} (L : List (α × β)) : UNZIP L = (MAP Prod.fst L, MAP Prod.snd L) := by
  induction L with | nil => rfl | cons p l ih => simp [UNZIP, ih]
theorem DISJOINT_SYM {α : Type} (s t : HOL.set α) : DISJOINT s t = DISJOINT t s := by
  simp only [DISJOINT]; congr 1; funext x; simp [INTER, IN, and_comm]
theorem ALOOKUP_MEM {α β : Type} (al : List (α × β)) (k : α) (v : β) : ALOOKUP al k = some v → MEM (k, v) al := by
  induction al with
  | nil => simp [ALOOKUP]
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [ALOOKUP]; by_cases h : a = k
    · simp only [h, if_true, Option.some.injEq]; rintro rfl; exact .head _
    · simp only [h, if_false]; exact fun k => .tail _ (ih k)
theorem ALOOKUP_APPEND_same {α β : Type} (l1 l2 l : List (α × β)) : ALOOKUP l1 = ALOOKUP l2 → ALOOKUP (l1 ++ l) = ALOOKUP (l2 ++ l) := by
  intro h; funext x; simp only [ALOOKUP_APPEND, h]
theorem EVERY_EL {α : Type} [Nonempty α] (l : List α) (P : α → Prop) : EVERY P l = ∀ n, n < LENGTH l → P (EL n l) := by
  simp only [EVERY_MEM, MEM_EL, eq_iff_iff]; exact ⟨fun h n k => h _ ⟨n, k, rfl⟩, fun h e ⟨n, k, q⟩ => q ▸ h n k⟩
theorem EVERY_DROP {α : Type} (P : α → Prop) (l : List α) (m : Nat) : EVERY P l → EVERY P (DROP m l) := by
  simp only [EVERY_MEM]; exact fun h e k => h e (List.mem_of_mem_drop k)
theorem MAP_EQ_f {α β : Type} (f1 f2 : α → β) (l : List α) : (MAP f1 l = MAP f2 l) = ∀ e, MEM e l → f1 e = f2 e := propext List.map_inj_left
theorem oEL_THM {α : Type} [Nonempty α] (xs : List α) (n : Nat) : oEL n xs = if n < LENGTH xs then some (EL n xs) else none := by
  induction xs generalizing n with
  | nil => cases n <;> simp [oEL]
  | cons a l ih => cases n <;> simp [oEL, EL, HD, TL, ih]
theorem oEL_EQ_EL {α : Type} [Nonempty α] (xs : List α) (n : Nat) (y : α) : (oEL n xs = some y) = (n < LENGTH xs ∧ y = EL n xs) := by
  rw [oEL_THM]; split <;> simp [*, eq_comm]
theorem LLOOKUP_THM {α : Type} [Nonempty α] (xs : List α) (n : Nat) : oEL n xs = if n < LENGTH xs then some (EL n xs) else none := oEL_THM xs n
theorem EL_SNOC {α : Type} [Nonempty α] (n : Nat) (l : List α) : n < LENGTH l → ∀ x, EL n (SNOC x l) = EL n l := by
  intro h x; rw [SNOC_APP]; exact EL_APPEND1 n l [x] h
theorem EL_ZIP {α β : Type} [Nonempty α] [Nonempty β] (l1 : List α) (l2 : List β) (n : Nat) : LENGTH l1 = LENGTH l2 ∧ n < LENGTH l1 → EL n (ZIP (l1, l2)) = (EL n l1, EL n l2) := by
  induction l1 generalizing l2 n with
  | nil => simp
  | cons a l ih => cases l2 with
    | nil => simp
    | cons b m => cases n with
      | zero => simp [ZIP, EL, HD]
      | succ n => simp only [ZIP, EL, TL, List.length_cons]; exact fun ⟨h, k⟩ => ih m n ⟨by simpa using h, by simpa using k⟩
theorem MEM_ZIP {α β : Type} [Nonempty α] [Nonempty β] (l1 : List α) (l2 : List β) (p : α × β) : LENGTH l1 = LENGTH l2 → (MEM p (ZIP (l1, l2)) = ∃ n, n < LENGTH l1 ∧ p = (EL n l1, EL n l2)) := by
  intro h; rw [show MEM p (ZIP (l1, l2)) = _ from MEM_EL _ _, eq_iff_iff]
  have e : LENGTH (ZIP (l1, l2)) = LENGTH l1 := (LENGTH_ZIP l1 l2 h).1
  exact ⟨fun ⟨n, a, b⟩ => ⟨n, Nat.lt_of_lt_of_eq a e, by rw [b, EL_ZIP _ _ _ ⟨h, Nat.lt_of_lt_of_eq a e⟩]⟩, fun ⟨n, a, b⟩ => ⟨n, Nat.lt_of_lt_of_eq a e.symm, by rw [b, EL_ZIP _ _ _ ⟨h, a⟩]⟩⟩
theorem ZIP_MAP {α β γ δ : Type} (l1 : List α) (l2 : List β) (f1 : α → γ) (f2 : β → δ) : LENGTH l1 = LENGTH l2 → ZIP (MAP f1 l1, l2) = MAP (fun p => (f1 p.1, p.2)) (ZIP (l1, l2)) ∧ ZIP (l1, MAP f2 l2) = MAP (fun p => (p.1, f2 p.2)) (ZIP (l1, l2)) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [ZIP]
  | cons a l ih => cases l2 with
    | nil => simp
    | cons b m => intro h; have := ih m (by simpa using h); simp_all [ZIP]
theorem REVERSE_ZIP {α β : Type} (l1 : List α) (l2 : List β) : LENGTH l1 = LENGTH l2 → REVERSE (ZIP (l1, l2)) = ZIP (REVERSE l1, REVERSE l2) := by
  intro h; induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [ZIP] at *
  | cons a l ih => cases l2 with
    | nil => simp at h
    | cons b m =>
      have e : l.length = m.length := by simpa using h
      have app : ∀ (x : List α) (y : List β), x.length = y.length → ZIP (x, y) ++ [(a, b)] = ZIP (x ++ [a], y ++ [b]) := by
        intro x; induction x with
        | nil => intro y; cases y <;> simp [ZIP]
        | cons c x ih => intro y; cases y with | nil => simp | cons d y => intro h; simp [ZIP, ih y (by simpa using h)]
      simp only [ZIP, REVERSE, List.reverse_cons] at *; rw [ih m e, app _ _ (by simpa using e)]
theorem DISJOINT_SUBSET {α : Type} (s t u : HOL.set α) : DISJOINT s t ∧ SUBSET u t → DISJOINT s u := by
  rintro ⟨h, k⟩; funext x; have := congrFun h x; simp only [INTER, EMPTY, IN, eq_iff_iff, iff_false] at *; exact fun ⟨a, b⟩ => this ⟨a, k x b⟩
theorem IN_DISJOINT {α : Type} (s t : HOL.set α) : DISJOINT s t = ¬∃ x, IN x s ∧ IN x t := by
  rw [eq_iff_iff]; exact ⟨fun h ⟨x, k⟩ => (congrFun h x).mp k, fun h => funext fun x => eq_false fun k => h ⟨x, k⟩⟩
theorem INTER_DEF {α : Type} (s t : HOL.set α) : INTER s t = fun x => IN x s ∧ IN x t := rfl
theorem LIST_LENGTH_COMPARE_SUC {α : Type} (l : List α) (x : Nat) : (x + 1 ≤ LENGTH l) = (∃ l' e1, x ≤ LENGTH l' ∧ l = e1 :: l') ∧ (LENGTH l ≥ x + 1) = (∃ l' e1, x ≤ LENGTH l' ∧ l = e1 :: l') ∧ (LENGTH l = x + 1) = (∃ l' e1, LENGTH l' = x ∧ l = e1 :: l') ∧ (x + 1 = LENGTH l) = ∃ l' e1, LENGTH l' = x ∧ l = e1 :: l' := by
  cases l with
  | nil => simp
  | cons a l => simp [eq_comm]
theorem EQ_REFL {α : Type} (x : α) : x = x := rfl
theorem EQ_TRANS {α : Type} (x y z : α) : x = y ∧ y = z → x = z := fun h => h.1.trans h.2
theorem EQ_IMPLIES (a b : Prop) : (a = b) → a → b := fun h => h.mp
theorem INT_OF_NUM (i : Int) : (int_of_num (Num i) = i) = (0 ≤ i) := by
  have h := Classical.epsilon_spec (p := fun n : Nat => if 0 ≤ i then i = (n : Int) else i = -(n : Int)) (by
    by_cases h : 0 ≤ i
    · exact ⟨i.toNat, by simp only [h, if_true]; omega⟩
    · exact ⟨(-i).toNat, by simp only [h, if_false]; omega⟩)
  change (if 0 ≤ i then i = (Num i : Int) else i = -(Num i : Int)) at h
  simp only [int_of_num, eq_iff_iff]; split at h <;> omega
theorem Hol4Lists_wf {α : Type} {R : α → α → Prop} (h : ∀ x, Acc R x) : WF R := by
  rintro B ⟨w, hw⟩
  induction h w with
  | intro w _ ih => exact Classical.byContradiction fun n => n ⟨w, hw, fun b r k => n (ih b r k)⟩
theorem Hol4Lists_acc {α : Type} {R : α → α → Prop} (h : WF R) (x : α) : Acc R x := Classical.byContradiction fun n =>
  let ⟨m, a, b⟩ := h (fun x => ¬Acc R x) ⟨x, n⟩; a (.intro m fun y r => Classical.byContradiction (b y r))
theorem WF_LESS : WF (LT.lt : Nat → Nat → Prop) := Hol4Lists_wf fun x => Nat.lt_wfRel.wf.apply x
theorem WF_EQ_INDUCTION_THM {α : Type} (R : α → α → Prop) : WF R = ∀ P : α → Prop, (∀ x, (∀ y, R y x → P y) → P x) → ∀ x, P x := by
  rw [eq_iff_iff]; exact ⟨fun h P k x => by induction Hol4Lists_acc h x with | intro x _ ih => exact k x ih, fun h => Hol4Lists_wf (h _ fun x k => .intro x k)⟩
theorem WF_LEX {α β : Type} (R : α → α → Prop) (Q : β → β → Prop) : WF R ∧ WF Q → WF (LEX R Q) := by
  rintro ⟨h, k⟩; refine Hol4Lists_wf fun ⟨a, b⟩ => ?_
  induction Hol4Lists_acc h a generalizing b with
  | intro a _ iha => induction Hol4Lists_acc k b with
    | intro b _ ihb => exact .intro _ fun ⟨c, d⟩ r => r.elim (fun r => iha c r d) fun ⟨e, r⟩ => by cases e; exact ihb d r
theorem PULL_EXISTS_r {α : Type} (P : α → Prop) (Q : Prop) : (Q ∧ ∃ x, P x) = ∃ x, Q ∧ P x := by simp
theorem DNF_ss : (∀ {α : Type} (P : α → Prop) (Q : Prop), ((∃ x, P x) → Q) = ∀ x, P x → Q) ∧ (∀ {α : Type} (P : α → Prop) (Q : Prop), ((∃ x, P x) ∧ Q) = ∃ x, P x ∧ Q) ∧ (∀ {α : Type} (P : α → Prop) (Q : Prop), (Q ∧ ∃ x, P x) = ∃ x, Q ∧ P x) ∧
    (∀ a b c : Prop, (a ∨ b → c) = ((a → c) ∧ (b → c))) ∧ (∀ a b c : Prop, (a ∧ (b ∨ c)) = (a ∧ b ∨ a ∧ c)) ∧ (∀ a b c : Prop, ((b ∨ c) ∧ a) = (b ∧ a ∨ c ∧ a)) ∧ (∀ {α : Type} (P Q : α → Prop), (∃ x, P x ∨ Q x) = ((∃ x, P x) ∨ ∃ x, Q x)) ∧ ∀ {α : Type} (P Q : α → Prop), (∀ x, P x ∧ Q x) = ((∀ x, P x) ∧ ∀ x, Q x) := by
  refine ⟨fun P Q => by simp, fun P Q => by simp, fun P Q => by simp, fun a b c => propext or_imp, fun a b c => propext and_or_left, fun a b c => propext or_and_right, fun P Q => propext exists_or, fun P Q => propext forall_and⟩
theorem LIST_TO_SET_APPEND {α : Type} (l1 l2 : List α) : LIST_TO_SET (l1 ++ l2) = UNION (LIST_TO_SET l1) (LIST_TO_SET l2) := by
  funext x; simp [LIST_TO_SET, UNION, IN]
theorem DISJOINT_INSERT {α : Type} (x : α) (s t : HOL.set α) : DISJOINT (INSERT x s) t = (DISJOINT s t ∧ ¬IN x t) := by
  simp only [IN_DISJOINT, INSERT, IN, eq_iff_iff, not_exists]
  exact ⟨fun h => ⟨fun y ⟨a, b⟩ => h y ⟨.inr a, b⟩, fun k => h x ⟨.inl rfl, k⟩⟩, fun ⟨h, k⟩ y ⟨a, b⟩ => a.elim (fun e => k (e ▸ b)) fun a => h y ⟨a, b⟩⟩
theorem DISJOINT_INSERT' {α : Type} (x : α) (s t : HOL.set α) : DISJOINT t (INSERT x s) = (DISJOINT t s ∧ ¬IN x t) := by
  rw [DISJOINT_SYM, DISJOINT_INSERT, DISJOINT_SYM]
theorem DISJOINT_UNION {α : Type} (s t u : HOL.set α) : DISJOINT (UNION s t) u = (DISJOINT s u ∧ DISJOINT t u) := by
  simp only [IN_DISJOINT, UNION, IN, eq_iff_iff, not_exists]
  exact ⟨fun h => ⟨fun y ⟨a, b⟩ => h y ⟨.inl a, b⟩, fun y ⟨a, b⟩ => h y ⟨.inr a, b⟩⟩, fun ⟨h, k⟩ y ⟨a, b⟩ => a.elim (fun a => h y ⟨a, b⟩) fun a => k y ⟨a, b⟩⟩
theorem DISJOINT_UNION' {α : Type} (s t u : HOL.set α) : DISJOINT u (UNION s t) = (DISJOINT u s ∧ DISJOINT u t) := by
  rw [DISJOINT_SYM, DISJOINT_UNION, DISJOINT_SYM, DISJOINT_SYM t]
theorem DISJOINT_UNION_BOTH {α : Type} (s t u : HOL.set α) : DISJOINT (UNION s t) u = (DISJOINT s u ∧ DISJOINT t u) ∧ DISJOINT u (UNION s t) = (DISJOINT s u ∧ DISJOINT t u) :=
  ⟨DISJOINT_UNION s t u, by rw [DISJOINT_SYM, DISJOINT_UNION]⟩
attribute [hol_ss] LIST_TO_SET_APPEND DISJOINT_INSERT DISJOINT_INSERT' DISJOINT_UNION DISJOINT_UNION'
attribute [hol_ss] ALL_DISTINCT_REVERSE HOL.SORTED HOL.REPLICATE
end Hol4Facts
