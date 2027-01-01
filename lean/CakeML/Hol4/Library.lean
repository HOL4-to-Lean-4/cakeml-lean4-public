import CakeML.Hol4.Tactics
import CakeML.Aux.PartA.Spt
import CakeML.Prelude.IndexedListRelations
import CakeML.Prelude.SetSep
import CakeML.Prelude.RichList
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Words
open scoped Hol4
/-! Facts of HOL4's library under HOL4's names, for the rewritten scripts. `[hol_ss]`: HOL4's simplifier uses the fact by itself. -/
open HOL set_sep
open Classical
namespace Hol4Facts
/-! logic -/
theorem PULL_EXISTS {α : Type} (P : α → Prop) (Q : Prop) : ((∃ x, P x) → Q) = ∀ x, P x → Q := by simp
theorem PULL_EXISTS' {α : Type} (P : α → Prop) (Q : Prop) : ((∃ x, P x) ∧ Q) = ∃ x, P x ∧ Q := by simp
theorem PULL_FORALL {α : Type} (P : α → Prop) (Q : Prop) : (Q → ∀ x, P x) = ∀ x, Q → P x := by grind
theorem FUN_EQ_THM {α β : Type} (f g : α → β) : (f = g) = ∀ x, f x = g x := propext ⟨fun h _ => h ▸ rfl, funext⟩
theorem AND_IMP_INTRO (a b c : Prop) : (a → b → c) = (a ∧ b → c) := by simp
theorem CONJ_COMM (a b : Prop) : (a ∧ b) = (b ∧ a) := by simp [and_comm]
theorem DISJ_COMM (a b : Prop) : (a ∨ b) = (b ∨ a) := by simp [or_comm]
theorem IMP_DISJ_THM (a b : Prop) : (a → b) = (¬a ∨ b) := by grind
theorem DISJ_IMP_THM (a b c : Prop) : (a ∨ b → c) = ((a → c) ∧ (b → c)) := by grind
theorem FORALL_AND_THM {α : Type} (P Q : α → Prop) : (∀ x, P x ∧ Q x) = ((∀ x, P x) ∧ ∀ x, Q x) := by grind
theorem LEFT_AND_OVER_OR (a b c : Prop) : (a ∧ (b ∨ c)) = (a ∧ b ∨ a ∧ c) := by grind
theorem RIGHT_AND_OVER_OR (a b c : Prop) : ((b ∨ c) ∧ a) = (b ∧ a ∨ c ∧ a) := by grind
theorem EXISTS_PROD {α β : Type} (P : α × β → Prop) : (∃ p, P p) = ∃ a b, P (a, b) := by simp
theorem FORALL_PROD {α β : Type} (P : α × β → Prop) : (∀ p, P p) = ∀ a b, P (a, b) := by simp
theorem PAIR_EQ {α β : Type} (a c : α) (b d : β) : ((a, b) = (c, d)) = (a = c ∧ b = d) := by simp
theorem o_DEF {α β γ : Type} (f : β → γ) (g : α → β) : f ∘ g = fun x => f (g x) := rfl
@[hol_ss] theorem K_THM {α β : Type} (x : α) (y : β) : K x y = x := rfl
theorem APPLY_UPDATE_THM {α β : Type} (f : α → β) (a b : α) (c : β) : UPDATE a c f b = if a = b then c else f b := rfl
@[hol_ss] theorem APPLY_UPDATE_same {α β : Type} (f : α → β) (a : α) (c : β) : UPDATE a c f a = c := by simp [UPDATE]
theorem IS_SOME_EXISTS {α : Type} (o : Option α) : (o.isSome = true) = ∃ x, o = some x := by cases o <;> simp
theorem SF : True := trivial
@[hol_ss] theorem THE_some {α : Type} [Nonempty α] (x : α) : THE (some x) = x := rfl
/-! numbers -/
theorem NOT_LESS (m n : Nat) : (¬m < n) = (n ≤ m) := by simp
theorem NOT_LESS_EQUAL (m n : Nat) : (¬m ≤ n) = (n < m) := by simp
theorem LESS_EQ_TRANS (m n p : Nat) : m ≤ n ∧ n ≤ p → m ≤ p := by omega
theorem LESS_TRANS (m n p : Nat) : m < n ∧ n < p → m < p := by omega
theorem LESS_LESS_EQ_TRANS (m n p : Nat) : m < n ∧ n ≤ p → m < p := by omega
theorem LESS_EQ_LESS_TRANS (m n p : Nat) : m ≤ n ∧ n < p → m < p := by omega
theorem LESS_EQ_EXISTS (m n : Nat) : (m ≤ n) = ∃ p, n = m + p := propext ⟨fun h => ⟨n - m, by omega⟩, fun ⟨p, h⟩ => by omega⟩
theorem LESS_MONO_MULT2 (m n i j : Nat) : m ≤ i ∧ n ≤ j → m * n ≤ i * j := fun ⟨a, b⟩ => Nat.mul_le_mul a b
theorem LEFT_ADD_DISTRIB (m n p : Nat) : p * (m + n) = p * m + p * n := Nat.mul_add ..
theorem RIGHT_ADD_DISTRIB (m n p : Nat) : (m + n) * p = m * p + n * p := Nat.add_mul ..
theorem MULT_COMM (m n : Nat) : m * n = n * m := Nat.mul_comm ..
theorem MULT_ASSOC (m n p : Nat) : m * (n * p) = m * n * p := (Nat.mul_assoc ..).symm
theorem SUB_PLUS (a b c : Nat) : a - (b + c) = a - b - c := by omega
theorem MULT_CLAUSES (m n : Nat) : m.succ * n = m * n + n := Nat.succ_mul ..
theorem MULT_DIV (n q : Nat) : 0 < n → q * n / n = q := fun h => Nat.mul_div_cancel q h
theorem EXP_ADD (p q n : Nat) : n ^ (p + q) = n ^ p * n ^ q := Nat.pow_add ..
theorem EXP (m n : Nat) : m ^ (n + 1) = m * m ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
theorem EXP_BASE_LE_IFF (b m n : Nat) : 1 < b → ((b ^ m ≤ b ^ n) = (m ≤ n)) := fun h => propext (Nat.pow_le_pow_iff_right h)
theorem DIV_LT_X (x y z : Nat) : 0 < z → (y / z < x) = (y < x * z) := fun h => propext (Nat.div_lt_iff_lt_mul h)
theorem X_LE_DIV (x y z : Nat) : 0 < z → (x ≤ y / z) = (x * z ≤ y) := fun h => propext (Nat.le_div_iff_mul_le h)
theorem X_LT_DIV (x y z : Nat) : 0 < z → (x < y / z) = ((x + 1) * z ≤ y) := fun h => propext (Nat.le_div_iff_mul_le h)
theorem DIV_EQ_X (x y z : Nat) : 0 < z → (y / z = x) = (x * z ≤ y ∧ y < (x + 1) * z) := fun h => by
  apply propext; rw [Nat.div_eq_iff h, Nat.succ_mul]; omega
theorem LESS_DIV_EQ_ZERO (r n : Nat) : r < n → r / n = 0 := Nat.div_eq_of_lt
theorem DIV_LE_MONOTONE (n x y : Nat) : 0 < n ∧ x ≤ y → x / n ≤ y / n := fun ⟨_, h⟩ => Nat.div_le_div_right h
theorem DIV_DIV_DIV_MULT (m n x : Nat) : x / m / n = x / (m * n) := Nat.div_div_eq_div_mul ..
theorem MAX_DEF (m n : Nat) : MAX m n = if m < n then n else m := rfl
theorem MIN_DEF (m n : Nat) : MIN m n = if m < n then m else n := rfl
theorem LESS_4 (n : Nat) : (n < 4) = (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) := by apply propext; omega
theorem LESS_8 (n : Nat) : (n < 8) = (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) := by apply propext; omega
theorem BIT_def' (b n : Nat) : BIT b n = ((n / 2 ^ b) % 2 = 1) := rfl
theorem BIT_testBit (b n : Nat) : BIT b n = (n.testBit b = true) := by simp only [BIT, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
theorem ODD_mod (n : Nat) : ODD n = (n % 2 = 1) := by
  induction n with
  | zero => simp [ODD]
  | succ n ih => simp only [ODD, ih, eq_iff_iff]; omega
theorem BIT0_ODD : BIT 0 = ODD := by funext n; simp [BIT, ODD_mod]
theorem ODD_MULT (m n : Nat) : ODD (m * n) = (ODD m ∧ ODD n) := by
  have h1 := Nat.mul_mod m n 2; simp only [ODD_mod, eq_iff_iff]; rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;> rw [h, h'] at h1 <;> omega
theorem ODD_ADD (m n : Nat) : ODD (m + n) = ¬(ODD m ↔ ODD n) := by simp only [ODD_mod, eq_iff_iff]; omega
theorem BITS_THM (h l n : Nat) : BITS h l n = (n / 2 ^ l) % 2 ^ (h + 1 - l) := rfl
/-! integers -/
theorem int_sub (x y : Int) : x - y = x + -y := Int.sub_eq_add_neg
theorem INT_NOT_LT (x y : Int) : (¬x < y) = (y ≤ x) := by simp
theorem INT_LE_LT (x y : Int) : (x ≤ y) = (x < y ∨ x = y) := by apply propext; omega
theorem INT_LDISTRIB (x y z : Int) : x * (y + z) = x * y + x * z := Int.mul_add ..
/-! lists -/
theorem LENGTH_CONS {α : Type} (l : List α) (n : Nat) : (l.length = n + 1) = ∃ h t, t.length = n ∧ l = h :: t := by
  cases l <;> simp [eq_comm]
theorem EL_zero {α : Type} [Nonempty α] (l : List α) : EL 0 l = HD l := by cases l <;> rfl
theorem EL_getElem {α : Type} [Nonempty α] (l : List α) (n : Nat) (h : n < l.length) : EL n l = l[n] := by
  induction l generalizing n with
  | nil => simp at h
  | cons x t ih => cases n with | zero => rfl | succ n => simpa [EL, TL] using ih n (by simpa using h)
theorem EL_MAP {α β : Type} [Nonempty α] [Nonempty β] (f : α → β) (n : Nat) (l : List α) : n < l.length → EL n (l.map f) = f (EL n l) := fun h => by
  rw [EL_getElem _ _ (by simpa using h), EL_getElem _ _ h]; simp
theorem MEM_EL {α : Type} [Nonempty α] (l : List α) (x : α) : (x ∈ l) = ∃ n, n < l.length ∧ x = EL n l := by
  apply propext; rw [List.mem_iff_getElem]
  exact ⟨fun ⟨n, h, e⟩ => ⟨n, h, by rw [EL_getElem _ _ h, e]⟩, fun ⟨n, h, e⟩ => ⟨n, h, by rw [e, EL_getElem _ _ h]⟩⟩
theorem EL_MEM {α : Type} [Nonempty α] (n : Nat) (l : List α) : n < l.length → EL n l ∈ l := fun h => by rw [EL_getElem _ _ h]; simp
theorem EL_LENGTH_APPEND {α : Type} [Nonempty α] (x : α) (a b : List α) : EL a.length (a ++ x :: b) = x := by
  rw [EL_getElem _ _ (by simp)]; simp
theorem EL_APPEND_EQN {α : Type} [Nonempty α] (a b : List α) (n : Nat) : n < (a ++ b).length → EL n (a ++ b) = if n < a.length then EL n a else EL (n - a.length) b := fun h => by
  rw [EL_getElem _ _ h, List.getElem_append]; split
  · rw [EL_getElem]
  · rw [EL_getElem]
theorem MAP_MAP_o {α β γ : Type} (f : β → γ) (g : α → β) (l : List α) : (l.map g).map f = l.map (f ∘ g) := by simp
theorem MEM_FLAT {α : Type} (x : α) (l : List (List α)) : (x ∈ l.flatten) = ∃ y, y ∈ l ∧ x ∈ y := by simp
theorem MEM_SPLIT {α : Type} (x : α) (l : List α) : (x ∈ l) = ∃ a b, l = a ++ x :: b := propext List.mem_iff_append
theorem LENGTH_NIL' {α : Type} (l : List α) : (0 = l.length) = (l = []) := by simp [eq_comm]
@[hol_ss] theorem ZIP_nil {α β : Type} : ZIP (([] : List α), ([] : List β)) = [] := by simp [ZIP]
@[hol_ss] theorem ZIP_cons {α β : Type} (a : α) (b : β) (s : List α) (t : List β) : ZIP (a :: s, b :: t) = (a, b) :: ZIP (s, t) := by simp [ZIP]
theorem ZIP_zip {α β : Type} (a : List α) (b : List β) : a.length = b.length → ZIP (a, b) = a.zip b := by
  induction a generalizing b with
  | nil => cases b <;> simp [ZIP]
  | cons x t ih => cases b <;> simp_all [ZIP]
theorem LENGTH_ZIP {α β : Type} (a : List α) (b : List β) : a.length = b.length → (ZIP (a, b)).length = a.length ∧ (ZIP (a, b)).length = b.length := fun h => by rw [ZIP_zip _ _ h]; simp [h]
theorem MAP_ZIP {α β : Type} (a : List α) (b : List β) : a.length = b.length → (ZIP (a, b)).map Prod.fst = a ∧ (ZIP (a, b)).map Prod.snd = b := fun h => by
  rw [ZIP_zip _ _ h]; exact ⟨List.map_fst_zip (by omega), List.map_snd_zip (by omega)⟩
theorem EVERY_DEF {α : Type} (P : α → Prop) : EVERY P [] = True ∧ ∀ h t, EVERY P (h :: t) = (P h ∧ EVERY P t) := ⟨rfl, fun _ _ => rfl⟩
theorem EVERY_MAP {α β : Type} (P : β → Prop) (f : α → β) (l : List α) : EVERY P (l.map f) = EVERY (fun x => P (f x)) l := by induction l <;> simp_all [EVERY]
theorem EVERY_CONJ {α : Type} (P Q : α → Prop) (l : List α) : EVERY (fun x => P x ∧ Q x) l = (EVERY P l ∧ EVERY Q l) := by induction l <;> simp_all [EVERY]; grind
theorem EVERY_MONOTONIC {α : Type} (P Q : α → Prop) (l : List α) : (∀ x, P x → Q x) → EVERY P l → EVERY Q l := by intro h; induction l <;> simp_all [EVERY]
theorem MAX_LIST_PROPERTY (l : List Nat) (x : Nat) : x ∈ l → x ≤ MAX_LIST l := by
  induction l with | nil => simp | cons h t ih => simp only [List.mem_cons, MAX_LIST, MAX]; intro h; split <;> grind
theorem SUM_eq_0 (l : List Nat) : (SUM l = 0) = ∀ x, x ∈ l → x = 0 := by induction l <;> simp_all [SUM]
theorem LIST_REL_LENGTH {α β : Type} (R : α → β → Prop) (x : List α) (y : List β) : LIST_REL R x y → x.length = y.length := by
  induction x generalizing y <;> cases y <;> simp_all [LIST_REL]; intro _; apply_assumption
theorem EVERY2_LENGTH {α β : Type} (R : α → β → Prop) (x : List α) (y : List β) : LIST_REL R x y → x.length = y.length := LIST_REL_LENGTH R x y
theorem EVERY2_IMP_LENGTH {α β : Type} (R : α → β → Prop) (x : List α) (y : List β) : LIST_REL R x y → x.length = y.length := LIST_REL_LENGTH R x y
@[hol_ss] theorem LIST_REL_nil {α β : Type} (R : α → β → Prop) (y : List β) : LIST_REL R [] y = (y = []) := by cases y <;> simp [LIST_REL]
@[hol_ss] theorem LIST_REL_nil' {α β : Type} (R : α → β → Prop) (x : List α) : LIST_REL R x [] = (x = []) := by cases x <;> simp [LIST_REL]
theorem LIST_REL_CONS1 {α β : Type} (R : α → β → Prop) (h : α) (t : List α) (y : List β) : LIST_REL R (h :: t) y = ∃ h' t', y = h' :: t' ∧ R h h' ∧ LIST_REL R t t' := by cases y <;> simp only [LIST_REL, eq_iff_iff] <;> grind
theorem LIST_REL_CONS2 {α β : Type} (R : α → β → Prop) (h : β) (t : List β) (x : List α) : LIST_REL R x (h :: t) = ∃ h' t', x = h' :: t' ∧ R h' h ∧ LIST_REL R t' t := by cases x <;> simp only [LIST_REL, eq_iff_iff] <;> grind
theorem LIST_REL_mono {α β : Type} (R S : α → β → Prop) (x : List α) (y : List β) : (∀ a b, R a b → S a b) → LIST_REL R x y → LIST_REL S x y := by
  intro h; induction x generalizing y <;> cases y <;> simp_all [LIST_REL]
theorem EVERY2_MEM_MONO {α β : Type} (R S : α → β → Prop) (x : List α) (y : List β) : (∀ a b, a ∈ x → b ∈ y → R a b → S a b) ∧ LIST_REL R x y → LIST_REL S x y := by
  induction x generalizing y <;> cases y <;> simp_all [LIST_REL]
theorem LIST_REL_APPEND_EQ {α β : Type} (R : α → β → Prop) (a c : List α) (b d : List β) : a.length = b.length → LIST_REL R (a ++ c) (b ++ d) = (LIST_REL R a b ∧ LIST_REL R c d) := by
  induction a generalizing b <;> cases b <;> simp_all [LIST_REL, and_assoc]
theorem LIST_REL_APPEND_IMP {α β : Type} (R : α → β → Prop) (a c : List α) (b d : List β) : LIST_REL R (a ++ c) (b ++ d) ∧ a.length = b.length → LIST_REL R a b ∧ LIST_REL R c d := fun ⟨h, e⟩ => by rwa [LIST_REL_APPEND_EQ _ _ _ _ _ e] at h
theorem LIST_REL_SPLIT1 {α β : Type} (R : α → β → Prop) (a c : List α) (y : List β) : LIST_REL R (a ++ c) y = ∃ b d, y = b ++ d ∧ LIST_REL R a b ∧ LIST_REL R c d := by
  apply propext; constructor
  · intro h; have e := LIST_REL_LENGTH _ _ _ h
    refine ⟨y.take a.length, y.drop a.length, by simp, ?_⟩
    apply LIST_REL_APPEND_IMP; simp only [List.take_append_drop, List.length_take]; simp only [List.length_append] at e; exact ⟨h, by omega⟩
  · rintro ⟨b, d, rfl, h, h'⟩; rw [LIST_REL_APPEND_EQ _ _ _ _ _ (LIST_REL_LENGTH _ _ _ h)]; exact ⟨h, h'⟩
theorem LIST_REL_EL_EQN {α β : Type} [Nonempty α] [Nonempty β] (R : α → β → Prop) (x : List α) (y : List β) : LIST_REL R x y = (x.length = y.length ∧ ∀ n, n < x.length → R (EL n x) (EL n y)) := by
  induction x generalizing y with
  | nil => cases y <;> simp [LIST_REL]
  | cons h t ih =>
    cases y with
    | nil => simp [LIST_REL]
    | cons h' t' =>
      simp only [LIST_REL, ih, List.length_cons, eq_iff_iff]
      constructor
      · rintro ⟨a, b, c⟩; refine ⟨by omega, fun n hn => ?_⟩; cases n with | zero => exact a | succ n => exact c n (by omega)
      · rintro ⟨a, b⟩; exact ⟨b 0 (by omega), by omega, fun n hn => b (n + 1) (by omega)⟩
theorem LIST_REL_MAP1 {α β γ : Type} (R : β → γ → Prop) (f : α → β) (x : List α) (y : List γ) : LIST_REL R (x.map f) y = LIST_REL (fun a b => R (f a) b) x y := by induction x generalizing y <;> cases y <;> simp_all [LIST_REL]
theorem LIST_REL_MAP2 {α β γ : Type} (R : α → γ → Prop) (f : β → γ) (x : List α) (y : List β) : LIST_REL R x (y.map f) = LIST_REL (fun a b => R a (f b)) x y := by induction x generalizing y <;> cases y <;> simp_all [LIST_REL]
theorem EVERY2_MAP {α β γ δ : Type} (R : γ → δ → Prop) (f : α → γ) (g : β → δ) (x : List α) (y : List β) : LIST_REL R (x.map f) (y.map g) = LIST_REL (fun a b => R (f a) (g b)) x y := by rw [LIST_REL_MAP1, LIST_REL_MAP2]
theorem REPLICATE_replicate {α : Type} (n : Nat) (x : α) : REPLICATE n x = List.replicate n x := by induction n <;> simp_all [REPLICATE, List.replicate_succ]
@[hol_ss] theorem LENGTH_REPLICATE {α : Type} (n : Nat) (x : α) : (REPLICATE n x).length = n := by simp [REPLICATE_replicate]
@[hol_ss] theorem LENGTH_LUPDATE {α : Type} (x : α) (n : Nat) (l : List α) : (LUPDATE x n l).length = l.length := by induction l generalizing n <;> cases n <;> simp_all [LUPDATE]
theorem LUPDATE_LENGTH {α : Type} (x y : α) (a b : List α) : LUPDATE x a.length (a ++ y :: b) = a ++ x :: b := by induction a <;> simp_all [LUPDATE]
/-! sets and finite maps -/
theorem UNION_COMM {α : Type} (s t : HOL.set α) : UNION s t = UNION t s := by funext x; simp [UNION, or_comm]
theorem UNION_ASSOC {α : Type} (s t u : HOL.set α) : UNION s (UNION t u) = UNION (UNION s t) u := by funext x; simp [UNION, or_assoc]
theorem SUBSET_TRANS {α : Type} (s t u : HOL.set α) : SUBSET s t ∧ SUBSET t u → SUBSET s u := fun ⟨a, b⟩ x h => b x (a x h)
@[hol_ss] theorem SUBSET_REFL {α : Type} (s : HOL.set α) : SUBSET s s := fun _ h => h
theorem INSERT_DEF {α : Type} (x y : α) (s : HOL.set α) : INSERT x s y = (y = x ∨ s y) := rfl
@[hol_ss] theorem GSPEC_app {α β : Type} (f : β → α × Prop) (v : α) : GSPEC f v = ∃ x, v = (f x).1 ∧ (f x).2 := by
  simp only [GSPEC, eq_iff_iff]; constructor
  · rintro ⟨x, h⟩; exact ⟨x, by rw [← h]; simp⟩
  · rintro ⟨x, h, h'⟩; exact ⟨x, by rw [h, ← eq_true h']⟩
@[hol_ss] theorem IMAGE_app {α β : Type} (f : α → β) (s : HOL.set α) (y : β) : IMAGE f s y = ∃ x, y = f x ∧ s x := rfl
@[hol_ss] theorem DIFF_app {α : Type} (s t : HOL.set α) (x : α) : DIFF s t x = (s x ∧ ¬t x) := rfl
@[hol_ss] theorem DELETE_app {α : Type} (s : HOL.set α) (x y : α) : DELETE s x y = (s y ∧ ¬y = x) := rfl
@[hol_ss] theorem LIST_TO_SET_app {α : Type} (l : List α) (x : α) : LIST_TO_SET l x = (x ∈ l) := rfl
@[hol_ss] theorem count_app (n m : Nat) : count n m = (m < n) := rfl
@[hol_ss] theorem BIGUNION_app {α : Type} (P : HOL.set (HOL.set α)) (x : α) : BIGUNION P x = ∃ s, P s ∧ s x := rfl
theorem DISJOINT_DEF {α : Type} (s t : HOL.set α) : DISJOINT s t = (INTER s t = EMPTY) := rfl
@[hol_ss] theorem FDOM_FUPDATE {α β : Type} (f : fmap α β) (k x : α) (v : β) : FDOM (FUPDATE f (k, v)) x = (x = k ∨ FDOM f x) := by
  simp only [FDOM, FUPDATE]; split <;> simp_all
theorem FAPPLY_FUPDATE_THM {α β : Type} [Nonempty β] (f : fmap α β) (k x : α) (v : β) : FAPPLY (FUPDATE f (k, v)) x = if x = k then v else FAPPLY f x := by
  simp only [FAPPLY, FUPDATE]; by_cases h : x = k <;> simp [h]
@[hol_ss] theorem FAPPLY_FUPDATE {α β : Type} [Nonempty β] (f : fmap α β) (k : α) (v : β) : FAPPLY (FUPDATE f (k, v)) k = v := by simp [FAPPLY_FUPDATE_THM]
theorem FRANGE_DEF {α β : Type} [Nonempty β] (f : fmap α β) (y : β) : FRANGE f y = ∃ x, FDOM f x ∧ FAPPLY f x = y := rfl
theorem SUBMAP_FLOOKUP {α β : Type} [Nonempty β] (f g : fmap α β) : SUBMAP f g → ∀ k v, FLOOKUP f k = some v → FLOOKUP g k = some v := by
  intro h k v e; have := h k; simp only [FDOM, FAPPLY, FLOOKUP] at *; grind
/-! words -/
theorem word_add_n2w {α : Type} (m n : Nat) : (n2w m : word α) + n2w n = n2w (m + n) := (BitVec.ofNat_add ..).symm
theorem word_mul_n2w {α : Type} (m n : Nat) : (n2w m : word α) * n2w n = n2w (m * n) := (BitVec.ofNat_mul ..).symm
theorem CART_EQ {α : Type} (a b : word α) : (a = b) = ∀ i, i < dimindex α → fcp_index a i = fcp_index b i := by
  apply propext; constructor
  · rintro rfl _ _; rfl
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi; have := h i hi; simp only [fcp_index, hi, if_true] at this; grind
theorem fcp_index_lt {α : Type} (w : word α) (i : Nat) : i < dimindex α → fcp_index w i = (w.getLsbD i = true) := fun h => by simp [fcp_index, h]
theorem word_index {α : Type} (n i : Nat) : i < dimindex α → fcp_index (n2w n : word α) i = BIT i n := fun h => by rw [fcp_index_lt _ _ h, BIT_testBit]; show ((BitVec.ofNat _ n).getLsbD i = true) = _; rw [BitVec.getLsbD_ofNat]; simp only [h, decide_true, Bool.true_and]
theorem word_index_n2w {α : Type} (n i : Nat) : i < dimindex α → fcp_index (n2w n : word α) i = BIT i n := word_index n i
theorem word_0 {α : Type} (i : Nat) : i < dimindex α → ¬fcp_index (n2w 0 : word α) i := fun h => by rw [fcp_index_lt _ _ h]; simp
theorem word_and_def {α : Type} (a b : word α) (i : Nat) : i < dimindex α → fcp_index (a &&& b) i = (fcp_index a i ∧ fcp_index b i) := fun h => by simp [fcp_index_lt _ _ h]
theorem word_or_def {α : Type} (a b : word α) (i : Nat) : i < dimindex α → fcp_index (a ||| b) i = (fcp_index a i ∨ fcp_index b i) := fun h => by simp [fcp_index_lt _ _ h]
theorem word_xor_def {α : Type} (a b : word α) (i : Nat) : i < dimindex α → fcp_index (a ^^^ b) i = ¬(fcp_index a i ↔ fcp_index b i) := fun h => by simp [fcp_index_lt _ _ h]
theorem word_lsl_def {α : Type} (w : word α) (n i : Nat) : i < dimindex α → fcp_index (w <<< n) i = (n ≤ i ∧ fcp_index w (i - n)) := fun h => by
  rw [fcp_index_lt _ _ h, fcp_index_lt _ _ (by omega), BitVec.getLsbD_shiftLeft]; simp only [h, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
theorem word_lsr_def {α : Type} (w : word α) (n i : Nat) : i < dimindex α → fcp_index (w >>> n) i = (i + n < dimindex α ∧ fcp_index w (i + n)) := fun h => by
  rw [fcp_index_lt _ _ h]; by_cases h' : i + n < dimindex α
  · rw [fcp_index_lt _ _ h', BitVec.getLsbD_ushiftRight, Nat.add_comm]; simp [h', Nat.add_comm i n]; intro _; omega
  · simp [h']; exact BitVec.getLsbD_of_ge _ _ (by omega)
theorem WORD_LO {α : Type} (a b : word α) : word_lo a b = (w2n a < w2n b) := rfl
theorem WORD_LS {α : Type} (a b : word α) : word_ls a b = (w2n a ≤ w2n b) := rfl
theorem WORD_ADD_ASSOC {α : Type} (a b c : word α) : a + (b + c) = a + b + c := (BitVec.add_assoc ..).symm
theorem WORD_ADD_COMM {α : Type} (a b : word α) : a + b = b + a := BitVec.add_comm ..
theorem WORD_LEFT_ADD_DISTRIB {α : Type} (a b c : word α) : a * (b + c) = a * b + a * c := BitVec.mul_add
theorem WORD_RIGHT_ADD_DISTRIB {α : Type} (a b c : word α) : (a + b) * c = a * c + b * c := BitVec.add_mul
theorem WORD_LEFT_AND_OVER_OR {α : Type} (a b c : word α) : a &&& (b ||| c) = a &&& b ||| a &&& c := by ext i; simp; grind
theorem WORD_NEG_MUL {α : Type} (a : word α) : -a = -(n2w 1) * a := by simp [n2w]
theorem WORD_MUL_LSL {α : Type} (a : word α) (n : Nat) : a <<< n = n2w (2 ^ n) * a := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq, Nat.mul_comm]
@[hol_ss] theorem w2n_n2w {α : Type} (n : Nat) : w2n (n2w n : word α) = n % dimword α := by simp [dimword]
theorem w2n_lt {α : Type} (w : word α) : w2n w < dimword α := by simpa [dimword] using w.isLt
theorem n2w_11 {α : Type} (m n : Nat) : ((n2w m : word α) = n2w n) = (m % dimword α = n % dimword α) := by
  apply propext; rw [← BitVec.toNat_inj]; simp [dimword]
theorem dimword_def' {α : Type} : dimword α = 2 ^ dimindex α := rfl
theorem ZERO_LT_dimword {α : Type} : 0 < dimword α := Nat.two_pow_pos _
theorem DIMINDEX_GT_0 {α : Type} : 0 < dimindex α := by unfold dimindex; split <;> omega
theorem BIT_1 (i : Nat) : BIT i 1 = (i = 0) := by
  rw [BIT_testBit]; cases i <;> simp [Nat.testBit_succ]
@[hol_ss] theorem BIT_ZERO (i : Nat) : BIT i 0 = False := by simp [BIT]
theorem fcp_BIT {α : Type} (w : word α) (i : Nat) : i < dimindex α → fcp_index w i = BIT i (w2n w) := fun h => by rw [fcp_index_lt _ _ h, BIT_testBit]; rfl
theorem word_w2w_def {α β : Type} (w : word α) (i : Nat) : i < dimindex β → fcp_index (w2w w : word β) i = (i < dimindex α ∧ fcp_index w i) := fun h => by
  unfold w2w; rw [word_index _ _ h, BIT_testBit]; by_cases h' : i < dimindex α
  · rw [fcp_BIT _ _ h', BIT_testBit]; simp [h']
  · simp [h']; exact BitVec.getLsbD_of_ge _ _ (by omega)
theorem testBit_MOD (k n i : Nat) : (n % 2 ^ k).testBit i = (decide (i < k) && n.testBit i) := Nat.testBit_mod_two_pow ..
theorem testBit_slice (h l n i : Nat) : (n % 2 ^ h - n % 2 ^ l).testBit i = (decide (l ≤ i ∧ i < h) && n.testBit i) := by
  by_cases hl : l ≤ h
  · have e : n % 2 ^ h - n % 2 ^ l = (n % 2 ^ h) / 2 ^ l * 2 ^ l := by
      have h1 : n % 2 ^ h % 2 ^ l = n % 2 ^ l := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hl)
      have h2 := Nat.div_add_mod (n % 2 ^ h) (2 ^ l)
      rw [h1, Nat.mul_comm] at h2; omega
    rw [e, Nat.testBit_mul_two_pow]
    by_cases hi : l ≤ i
    · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi, Nat.testBit_mod_two_pow]; simp [hi]
    · simp [hi]
  · have : n % 2 ^ h ≤ n % 2 ^ l := by
      have h1 : n % 2 ^ l % 2 ^ h = n % 2 ^ h := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
      rw [← h1]; exact Nat.mod_le _ _
    rw [Nat.sub_eq_zero_of_le this]; simp; omega
theorem word_slice_alt_def {α : Type} (h l : Nat) (w : word α) (i : Nat) : i < dimindex α → fcp_index (word_slice_alt h l w) i = (l ≤ i ∧ i < h ∧ fcp_index w i) := fun hi => by
  unfold word_slice_alt; rw [word_index _ _ hi, BIT_testBit, fcp_BIT _ _ hi, BIT_testBit]; simp only [MOD_2EXP]; rw [testBit_slice]; simp [and_assoc]
theorem word_slice_def {α : Type} (h l : Nat) (w : word α) (i : Nat) : i < dimindex α → fcp_index (word_slice h l w) i = (l ≤ i ∧ i ≤ h ∧ fcp_index w i) := fun hi => by
  unfold word_slice; rw [word_index _ _ hi, BIT_testBit, fcp_BIT _ _ hi, BIT_testBit]; simp only [SLICE, MOD_2EXP]; rw [testBit_slice]; simp [and_assoc, Nat.lt_succ_iff]
theorem word_bits_def {α : Type} (h l : Nat) (w : word α) (i : Nat) : i < dimindex α → fcp_index (word_bits h l w) i = (i + l ≤ h ∧ i + l < dimindex α ∧ fcp_index w (i + l)) := fun hi => by
  unfold word_bits; rw [word_index _ _ hi, BIT_testBit, BITS_THM, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h' : i + l < dimindex α
  · rw [fcp_BIT _ _ h', BIT_testBit]; simp [h']; intro _; omega
  · have : w.toNat.testBit (i + l) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [h', this]
/-! separation logic -/
theorem STAR_def' {α : Type} (p q : HOL.set (HOL.set α)) (s : HOL.set α) : STAR p q s = ∃ u v, SPLIT s (u, v) ∧ p u ∧ q v := rfl
theorem STAR_COMM {α : Type} (p q : HOL.set (HOL.set α)) : STAR p q = STAR q p := by
  have h : ∀ (p q : HOL.set (HOL.set α)) s, STAR p q s → STAR q p s := by
    rintro p q s ⟨u, v, ⟨a, b⟩, c, d⟩
    exact ⟨v, u, ⟨by rw [← a]; exact UNION_COMM _ _, by rw [DISJOINT] at *; rw [← b]; funext x; simp [INTER, and_comm]⟩, d, c⟩
  funext s; exact propext ⟨h _ _ s, h _ _ s⟩
theorem STAR_ASSOC {α : Type} (p q r : HOL.set (HOL.set α)) : STAR p (STAR q r) = STAR (STAR p q) r := by
  funext s; apply propext; constructor
  · rintro ⟨u, v, ⟨rfl, b⟩, c, u', v', ⟨rfl, b'⟩, c', d'⟩
    have b := fun x => congrFun b x; have b' := fun x => congrFun b' x
    simp only [INTER, UNION, EMPTY] at b b'
    refine ⟨UNION u u', v', ⟨(UNION_ASSOC _ _ _).symm, ?_⟩, ⟨u, u', ⟨rfl, ?_⟩, c, c'⟩, d'⟩ <;> (funext x; have := b x; have := b' x; simp only [INTER, UNION, EMPTY]; grind)
  · rintro ⟨u, v, ⟨rfl, b⟩, ⟨u', v', ⟨rfl, b'⟩, c', d'⟩, c⟩
    have b := fun x => congrFun b x; have b' := fun x => congrFun b' x
    simp only [INTER, UNION, EMPTY] at b b'
    refine ⟨u', UNION v' v, ⟨UNION_ASSOC _ _ _, ?_⟩, c', ⟨v', v, ⟨rfl, ?_⟩, d', c⟩⟩ <;> (funext x; have := b x; have := b' x; simp only [INTER, UNION, EMPTY]; grind)
theorem emp_STAR {α : Type} (p : HOL.set (HOL.set α)) : STAR emp p = p := by
  funext s; apply propext; constructor
  · rintro ⟨u, v, ⟨rfl, _⟩, rfl, d⟩; have : UNION EMPTY v = v := by { funext x; simp [UNION, EMPTY] }
    rwa [this]
  · intro h; exact ⟨EMPTY, s, ⟨by funext x; simp [UNION, EMPTY], by funext x; simp [INTER, EMPTY]⟩, rfl, h⟩
theorem cond_STAR {α : Type} (c : Prop) (p : HOL.set (HOL.set α)) (s : HOL.set α) : STAR (set_sep.cond c) p s = (c ∧ p s) ∧ STAR p (set_sep.cond c) s = (c ∧ p s) := by
  have h : STAR (set_sep.cond c) p s = (c ∧ p s) := by
    by_cases hc : c
    · have : set_sep.cond (α := α) c = emp := by funext s; simp [set_sep.cond, emp, hc]
      rw [this, emp_STAR]; simp [hc]
    · simp only [hc, false_and, eq_iff_iff, iff_false]; rintro ⟨u, v, _, h, _⟩; exact h.2
  exact ⟨h, by rw [STAR_COMM]; exact h⟩
theorem SEP_EXISTS_THM {α β : Type} (p : β → HOL.set (HOL.set α)) (s : HOL.set α) : SEP_EXISTS p s = ∃ x, p x s := rfl
theorem STAR_EXISTS {α β : Type} (p : β → HOL.set (HOL.set α)) (q : HOL.set (HOL.set α)) : STAR (SEP_EXISTS p) q = SEP_EXISTS fun x => STAR (p x) q := by
  funext s; apply propext; constructor
  · rintro ⟨u, v, a, ⟨x, b⟩, c⟩; exact ⟨x, u, v, a, b, c⟩
  · rintro ⟨x, u, v, a, b, c⟩; exact ⟨u, v, a, ⟨x, b⟩, c⟩
theorem SEP_CLAUSES {α : Type} (p : HOL.set (HOL.set α)) : STAR emp p = p ∧ STAR p emp = p ∧ STAR (set_sep.cond True) p = p ∧ STAR p (set_sep.cond True) = p := by
  have : set_sep.cond (α := α) True = emp := by funext s; simp [set_sep.cond, emp]
  rw [this, STAR_COMM p, emp_STAR]; simp
theorem SEP_CLAUSES' {α β : Type} (p : β → HOL.set (HOL.set α)) (q : HOL.set (HOL.set α)) : STAR (SEP_EXISTS p) q = (SEP_EXISTS fun x => STAR (p x) q) ∧ STAR q (SEP_EXISTS p) = SEP_EXISTS fun x => STAR q (p x) := by
  refine ⟨STAR_EXISTS p q, ?_⟩; rw [STAR_COMM, STAR_EXISTS]; congr 1; funext x; exact STAR_COMM _ _
end Hol4Facts

/-! sparse trees -/
namespace Hol4Facts
open HOL sptree
theorem lookup_map {α β : Type} (f : α → β) (t : spt α) (k : Nat) : sptree.lookup k (sptree.map f t) = OPTION_MAP f (sptree.lookup k t) := by rw [Aux.lookup_map]; cases sptree.lookup k t <;> rfl
theorem domain_lookup {α : Type} (t : spt α) (k : Nat) : (k ∈ domain t) = ∃ v, sptree.lookup k t = some v := propext (Aux.mem_domain t k)
theorem domain_lookup' {α : Type} (t : spt α) (k : Nat) : domain t k = ∃ v, sptree.lookup k t = some v := propext (Aux.mem_domain t k)
theorem lookup_insert {α : Type} (a : α) (k' : Nat) (t : spt α) (k : Nat) : sptree.lookup k (sptree.insert k' a t) = if k = k' then some a else sptree.lookup k t := Aux.lookup_insert a k' t k
theorem lookup_delete {α : Type} (t : spt α) (k' k : Nat) : sptree.lookup k (sptree.delete k' t) = if k = k' then none else sptree.lookup k t := by rw [Aux.lookup_delete]
theorem lookup_union {α : Type} (t1 t2 : spt α) (k : Nat) : sptree.lookup k (sptree.union t1 t2) = match sptree.lookup k t1 with | none => sptree.lookup k t2 | some v => some v := by rw [Aux.lookup_union]; cases sptree.lookup k t1 <;> rfl
theorem lookup_inter {α β : Type} (t1 : spt α) (t2 : spt β) (k : Nat) : sptree.lookup k (sptree.inter t1 t2) = match sptree.lookup k t1, sptree.lookup k t2 with | some v, some _ => some v | _, _ => none := by rw [Aux.lookup_inter]; cases sptree.lookup k t1 <;> cases sptree.lookup k t2 <;> rfl
theorem lookup_inter_alt {α β : Type} (t1 : spt α) (t2 : spt β) (k : Nat) : sptree.lookup k (sptree.inter t1 t2) = if k ∈ domain t2 then sptree.lookup k t1 else none := by
  rw [lookup_inter]; simp only [domain_lookup]; cases sptree.lookup k t1 <;> cases sptree.lookup k t2 <;> simp
theorem lookup_fromAList {α : Type} (l : List (Nat × α)) (k : Nat) : sptree.lookup k (sptree.fromAList l) = ALOOKUP l k := Aux.lookup_fromAList l k
theorem domain_map {α β : Type} (f : α → β) (t : spt α) : domain (sptree.map f t) = domain t := by
  funext k; apply propext; rw [Aux.domain_iff, Aux.domain_iff, Aux.lookup_map]; cases sptree.lookup k t <;> simp
theorem domain_insert {α : Type} (k : Nat) (v : α) (t : spt α) : domain (sptree.insert k v t) = INSERT k (domain t) := by
  funext j; apply propext; rw [Aux.domain_iff, Aux.lookup_insert]; show _ ↔ (j = k ∨ _); rw [Aux.domain_iff]; by_cases h : j = k <;> simp [h]
theorem lookup_NONE_domain {α : Type} (t : spt α) (k : Nat) : (sptree.lookup k t = none) = ¬ (k ∈ domain t) := by rw [domain_lookup]; cases sptree.lookup k t <;> simp
attribute [hol_ss] domain_map domain_insert
end Hol4Facts

/-! more on lists and maps -/
namespace Hol4Facts
open HOL
attribute [hol_ss] HOL.PAIR_MAP HOL.I
theorem NULL_EQ {α : Type} (l : List α) : NULL l = (l = []) := by cases l <;> simp [NULL]
theorem EL_APPEND1 {α : Type} [Nonempty α] (n : Nat) (a b : List α) : n < a.length → EL n (a ++ b) = EL n a := fun h => by
  rw [EL_getElem _ _ (by simp; omega), EL_getElem _ _ h, List.getElem_append_left h]
theorem EL_APPEND2 {α : Type} [Nonempty α] (a : List α) (n : Nat) (b : List α) : a.length ≤ n → EL n (a ++ b) = EL (n - a.length) b := by
  intro h; induction a generalizing n with
  | nil => simp
  | cons x a ih => cases n with
    | zero => simp at h
    | succ n => simp only [List.length_cons, List.cons_append, Nat.add_sub_add_right] at *; rw [← ih n (by omega)]; rfl
theorem MEM_FILTER {α : Type} (P : α → Prop) [DecidablePred P] (l : List α) (x : α) : (x ∈ l.filter (fun y => decide (P y))) = (P x ∧ x ∈ l) := by simp [and_comm]
theorem FST {α β : Type} (a : α) (b : β) : (a, b).1 = a := rfl
theorem SND {α β : Type} (a : α) (b : β) : (a, b).2 = b := rfl
theorem LAMBDA_PROD {α β γ : Type} (P : α × β → γ) : (fun p => P p) = fun (a, b) => P (a, b) := rfl
theorem ALOOKUP_MAP {α β γ : Type} (f : β → γ) (l : List (α × β)) : ALOOKUP (l.map fun (x, y) => (x, f y)) = OPTION_MAP f ∘ ALOOKUP l := by
  funext k; induction l with
  | nil => rfl
  | cons p l ih => obtain ⟨a, b⟩ := p; simp only [List.map_cons, ALOOKUP, Function.comp] at *; split <;> simp_all [OPTION_MAP]
theorem SNOC_INDUCT {α : Type} (P : List α → Prop) : P [] ∧ (∀ l, P l → ∀ x, P (SNOC x l)) → ∀ l, P l := by
  rintro ⟨h0, h1⟩ l; rw [← l.reverse_reverse]; induction l.reverse with
  | nil => exact h0
  | cons a t ih =>
    have e : ∀ (a : α) l, SNOC a l = l ++ [a] := by intro a l; first | rfl | (induction l <;> simp_all [SNOC])
    rw [List.reverse_cons, ← e]; exact h1 _ ih a
end Hol4Facts

namespace Hol4Facts
open HOL
@[hol_ss] theorem LIST_TO_SET_nil {α : Type} : LIST_TO_SET ([] : List α) = EMPTY := by funext x; simp [LIST_TO_SET, EMPTY]
theorem LIST_TO_SET_cons {α : Type} (h : α) (t : List α) : LIST_TO_SET (h :: t) = INSERT h (LIST_TO_SET t) := by funext x; apply propext; show x ∈ h :: t ↔ (x = h ∨ x ∈ t); simp
@[hol_ss] theorem BIGUNION_EMPTY {α : Type} : BIGUNION (EMPTY : HOL.set (HOL.set α)) = EMPTY := by funext x; apply propext; constructor <;> (first | (rintro ⟨s, h, h'⟩; first | exact h | exact h' | exact h.elim) | exact False.elim)
@[hol_ss] theorem UNION_EMPTY_left {α : Type} (s : HOL.set α) : UNION EMPTY s = s := by funext x; exact propext ⟨fun h => h.elim False.elim id, .inr⟩
@[hol_ss] theorem UNION_EMPTY_right {α : Type} (s : HOL.set α) : UNION s EMPTY = s := by funext x; exact propext ⟨fun h => h.elim id False.elim, .inl⟩
@[hol_ss] theorem INTER_EMPTY_left {α : Type} (s : HOL.set α) : INTER EMPTY s = EMPTY := by funext x; exact propext ⟨fun h => h.1, False.elim⟩
@[hol_ss] theorem INTER_EMPTY_right {α : Type} (s : HOL.set α) : INTER s EMPTY = EMPTY := by funext x; exact propext ⟨fun h => h.2, False.elim⟩
@[hol_ss] theorem lookup_LN {α : Type} (k : Nat) : sptree.lookup k (spt.LN : spt α) = none := by simp [sptree.lookup]
@[hol_ss] theorem domain_LN {α : Type} : sptree.domain (spt.LN : spt α) = EMPTY := rfl
@[hol_ss] theorem ALOOKUP_nil {α β : Type} (k : α) : ALOOKUP ([] : List (α × β)) k = none := rfl
@[hol_ss] theorem mem_domain_app {α : Type} (k : Nat) (t : spt α) : (k ∈ sptree.domain t) = sptree.domain t k := rfl
theorem LIST_RELi_EL_EQN {α β : Type} [Nonempty α] [Nonempty β] (R : Nat → α → β → Prop) (x : List α) (y : List β) : LIST_RELi R x y = (x.length = y.length ∧ ∀ i, i < x.length → R i (EL i x) (EL i y)) := by
  apply propext; constructor
  · intro h; induction h with
    | nil => simp
    | @snoc a b l1 l2 hr _ ih =>
      obtain ⟨e, ih⟩ := ih; refine ⟨by simp [e], fun i hi => ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      by_cases hl : i < l1.length
      · rw [EL_APPEND1 _ _ _ hl, EL_APPEND1 _ _ _ (e ▸ hl)]; exact ih i hl
      · have : i = l1.length := by omega
        subst this; rw [EL_LENGTH_APPEND, e, EL_LENGTH_APPEND, ← e]; exact hr
  · rw [← x.reverse_reverse]; generalize x.reverse = x'; intro ⟨e, h⟩
    induction x' generalizing y with
    | nil => simp at e; have : y = [] := List.length_eq_zero_iff.1 (by simpa using e.symm)
             subst this; exact .nil
    | cons a t ih =>
      rcases y.eq_nil_or_concat with rfl | ⟨y', b, rfl⟩
      · simp at e
      · simp only [List.reverse_cons, List.concat_eq_append] at *
        have e' : t.reverse.length = y'.length := by simpa using e
        refine .snoc ?_ (ih _ e' fun i hi => ?_)
        · have := h t.reverse.length (by simp); rwa [EL_LENGTH_APPEND, e', EL_LENGTH_APPEND, ← e'] at this
        · have := h i (by simp at *; omega); rwa [EL_APPEND1 _ _ _ hi, EL_APPEND1 _ _ _ (e' ▸ hi)] at this
theorem SNOC_APPEND {α : Type} (a : α) (l : List α) : SNOC a l = l ++ [a] := by first | rfl | (induction l <;> simp_all [SNOC])
theorem EVERY_GENLIST {α : Type} (P : α → Prop) (f : Nat → α) (n : Nat) : EVERY P (GENLIST f n) = ∀ i, i < n → P (f i) := by
  have e : ∀ (P : α → Prop) (l : List α), EVERY P l ↔ ∀ x ∈ l, P x := by intro P l; induction l <;> simp_all [EVERY]
  have g : ∀ n x, x ∈ GENLIST f n ↔ ∃ i, i < n ∧ f i = x := by
    intro n x; induction n with
    | zero => simp [GENLIST]
    | succ n ih => simp only [GENLIST, SNOC_APPEND, List.mem_append, List.mem_singleton, ih]; constructor
                   · rintro (⟨i, h, r⟩ | r); exact ⟨i, by omega, r⟩; exact ⟨n, by omega, r.symm⟩
                   · rintro ⟨i, h, r⟩; by_cases q : i = n; exact .inr (q ▸ r.symm); exact .inl ⟨i, by omega, r⟩
  apply propext; rw [e]; constructor
  · intro h i hi; exact h _ ((g n _).2 ⟨i, hi, rfl⟩)
  · intro h x hx; obtain ⟨i, hi, rfl⟩ := (g n x).1 hx; exact h i hi
end Hol4Facts
