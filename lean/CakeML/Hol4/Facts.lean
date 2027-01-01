import CakeML.Hol4.Library
import CakeML.Hol4.Base
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Prelude.RichList
open scoped Hol4
/-! HOL4's defining equations where the release computes in another way, and the simplifier set -/
open HOL gc_shared
attribute [hol_ss] LENGTH APPEND MAP MEM SUM EVERY EXISTS FLAT EL REVERSE TAKE DROP FILTER UNCURRY CURRY isPREFIX IN EMPTY INSERT LIST_REL
  gc_shared.Pointer gc_shared.Data gc_shared.Unused gc_shared.ForwardPointer gc_shared.DataElement
 
namespace Hol4Facts
theorem foldl_add (xs : List Nat) (a : Nat) : xs.foldl (· + ·) a = a + SUM xs := by
  induction xs generalizing a with | nil => simp [SUM] | cons h t ih => simp [ih, SUM]; omega
theorem heap_length_def {α β : Type} (xs : List (heap_element α β)) : heap_length xs = SUM (xs.map el_length) := by simp [heap_length, foldl_add]
@[hol_ss] theorem heap_length_NIL {α β : Type} : heap_length ([] : List (heap_element α β)) = 0 := rfl
@[hol_ss] theorem SUM_APPEND (a b : List Nat) : SUM (a ++ b) = SUM a + SUM b := by induction a <;> simp_all [SUM, Nat.add_assoc]
@[hol_ss] theorem EVERY_APPEND {α : Type} (P : α → Prop) (a b : List α) : EVERY P (a ++ b) = (EVERY P a ∧ EVERY P b) := by induction a <;> simp_all [EVERY, and_assoc]
theorem EVERY_MEM {α : Type} (P : α → Prop) (l : List α) : EVERY P l = ∀ e, e ∈ l → P e := by induction l <;> simp_all [EVERY]
@[hol_ss] theorem FILTER_APPEND {α : Type} (P : α → Prop) (a b : List α) : FILTER P (a ++ b) = FILTER P a ++ FILTER P b := by
  induction a with | nil => rfl | cons h t ih => simp only [List.cons_append, FILTER, ih]; split <;> rfl
@[hol_ss] theorem IS_PREFIX_REFL {α : Type} (x : List α) : isPREFIX x x := by induction x <;> simp_all [isPREFIX]
@[hol_ss] theorem IS_SUFFIX_REFL {α : Type} (x : List α) : IS_SUFFIX x x := ⟨[], rfl⟩
@[hol_ss] theorem isPREFIX_APPEND {α : Type} (x y : List α) : isPREFIX x (x ++ y) := by induction x <;> simp_all [isPREFIX]
theorem IS_SUFFIX_compute {α : Type} (l1 l2 : List α) : IS_SUFFIX l1 l2 = isPREFIX l2.reverse l1.reverse := by
  have h : ∀ a b : List α, isPREFIX a b ↔ ∃ c, b = a ++ c := by
    intro a; induction a with
    | nil => intro b; simp [isPREFIX]
    | cons x a ih => intro b; cases b <;> simp [isPREFIX, ih, eq_comm]
  rw [h, eq_iff_iff]; constructor
  · rintro ⟨l, rfl⟩; exact ⟨l.reverse, by simp⟩
  · rintro ⟨c, hc⟩; exact ⟨c.reverse, by rw [← List.reverse_reverse l1, hc]; simp⟩
theorem IS_SUFFIX_TRANS {α : Type} (x y z : List α) : IS_SUFFIX x y ∧ IS_SUFFIX y z → IS_SUFFIX x z := by
  rintro ⟨⟨a, rfl⟩, b, rfl⟩; exact ⟨a ++ b, by simp⟩
@[hol_ss] theorem SUBSET_UNION_l {α : Type} (s t : HOL.set α) : SUBSET s (UNION s t) := fun _ h => Or.inl h
@[hol_ss] theorem SUBSET_UNION_r {α : Type} (s t : HOL.set α) : SUBSET s (UNION t s) := fun _ h => Or.inr h
theorem EXTENSION {α : Type} (s t : HOL.set α) : (s = t) = ∀ x, IN x s = IN x t := propext ⟨fun h _ => h ▸ rfl, fun h => funext h⟩
@[hol_ss] theorem IN_UNION {α : Type} (x : α) (s t : HOL.set α) : IN x (UNION s t) = (IN x s ∨ IN x t) := rfl
@[hol_ss] theorem IN_INTER {α : Type} (x : α) (s t : HOL.set α) : IN x (INTER s t) = (IN x s ∧ IN x t) := rfl
theorem IN_DEF {α : Type} (x : α) (s : HOL.set α) : IN x s = s x := rfl
theorem SUBSET_DEF {α : Type} (s t : HOL.set α) : SUBSET s t = ∀ x, IN x s → IN x t := rfl
theorem MEM_APPEND {α : Type} (x : α) (a b : List α) : (x ∈ a ++ b) = (x ∈ a ∨ x ∈ b) := by simp
theorem MEM_MAP {α β : Type} (f : α → β) (y : β) (l : List α) : (y ∈ l.map f) = ∃ x, y = f x ∧ x ∈ l := by simp [eq_comm, and_comm]
@[hol_ss] theorem LIST_TO_SET_IN {α : Type} (x : α) (l : List α) : IN x (LIST_TO_SET l) = (x ∈ l) := rfl
theorem LENGTH_NIL {α : Type} (l : List α) : (l.length = 0) = (l = []) := by simp
theorem EXTENSION' {α : Type} (s t : α → Prop) : (s = t) = ∀ x, s x = t x := propext ⟨fun h _ => h ▸ rfl, fun h => funext h⟩
@[hol_ss] theorem UNION_app {α : Type} (x : α) (s t : HOL.set α) : UNION s t x = (s x ∨ t x) := rfl
@[hol_ss] theorem INTER_app {α : Type} (x : α) (s t : HOL.set α) : INTER s t x = (s x ∧ t x) := rfl
theorem DISJ_ASSOC (a b c : Prop) : (a ∨ b ∨ c) = ((a ∨ b) ∨ c) := by simp [or_assoc]
theorem CONJ_ASSOC (a b c : Prop) : (a ∧ b ∧ c) = ((a ∧ b) ∧ c) := by simp [and_assoc]
theorem ADD_ASSOC (a b c : Nat) : a + (b + c) = a + b + c := (Nat.add_assoc ..).symm
theorem ADD_COMM (a b : Nat) : a + b = b + a := Nat.add_comm ..
theorem APPEND_NIL {α : Type} (l : List α) : l ++ [] = l := by simp
theorem BIJ_DEF {α β : Type} (f : α → β) (s : HOL.set α) (t : HOL.set β) : BIJ f s t = (INJ f s t ∧ SURJ f s t) := rfl
theorem SURJ_DEF {α β : Type} (f : α → β) (s : HOL.set α) (t : HOL.set β) : SURJ f s t = ((∀ x, s x → t (f x)) ∧ ∀ x, t x → ∃ y, s y ∧ f y = x) := rfl
theorem INJ_DEF {α β : Type} (f : α → β) (s : HOL.set α) (t : HOL.set β) : INJ f s t = ((∀ x, s x → t (f x)) ∧ ∀ x y, s x → s y → f x = f y → x = y) := rfl
open Classical in
@[hol_ss] theorem FLOOKUP_UPDATE {α β : Type} (f : fmap α β) (k x : α) (v : β) : FLOOKUP (FUPDATE f (k, v)) x = if x = k then some v else FLOOKUP f x := by simp only [FLOOKUP, FUPDATE]

theorem IS_PREFIX_TRANS {α : Type} (x y z : List α) : isPREFIX y x ∧ isPREFIX z y → isPREFIX z x := by
  induction x generalizing y z <;> cases y <;> cases z <;> simp_all [isPREFIX]
  grind
theorem IMP_IMP (a b c : Prop) : a ∧ (b → c) → (a → b) → c := fun ⟨x, y⟩ z => y (z x)
theorem FLOOKUP_DEF {α β : Type} [Nonempty β] (f : fmap α β) (x : α) : FLOOKUP f x = open Classical in if FDOM f x then some (FAPPLY f x) else none := by
  cases h : f.look x <;> simp [FLOOKUP, FDOM, FAPPLY, h]
theorem EQ_SYM_EQ {α : Type} (x y : α) : (x = y) = (y = x) := propext eq_comm
@[hol_ss] theorem APPEND_ASSOC {α : Type} (a b c : List α) : a ++ (b ++ c) = a ++ b ++ c := by simp
theorem CONS_APPEND {α : Type} (h : α) (t : List α) : h :: t = [h] ++ t := rfl
theorem EVERY2_refl {α : Type} (R : α → α → Prop) (l : List α) : (∀ x, x ∈ l → R x x) → LIST_REL R l l := by
  induction l <;> simp_all [LIST_REL]
end Hol4Facts

/-! finite maps and closures -/
namespace Hol4Facts
open HOL Classical
theorem fmap_ext {α β : Type} (f g : fmap α β) (h : ∀ x, f.look x = g.look x) : f = g := by
  cases f; cases g; cases (funext h : _ = _); rfl
theorem fmap_EQ_THM {α β : Type} [Nonempty β] (f g : fmap α β) : (FDOM f = FDOM g ∧ ∀ x, IN x (FDOM f) → FAPPLY f x = FAPPLY g x) = (f = g) := by
  refine propext ⟨fun ⟨h, k⟩ => fmap_ext _ _ fun x => ?_, fun h => h ▸ ⟨rfl, fun _ _ => rfl⟩⟩
  have h := congrFun h x; have k := k x
  simp only [IN, FDOM, FAPPLY] at *
  cases h1 : f.look x <;> cases h2 : g.look x <;> simp_all
theorem DRESTRICT_DEF {α β : Type} [Nonempty β] (f : fmap α β) (r : HOL.set α) : FDOM (DRESTRICT f r) = INTER (FDOM f) r ∧
    ∀ x, FAPPLY (DRESTRICT f r) x = if IN x (INTER (FDOM f) r) then FAPPLY f x else FAPPLY FEMPTY x := by
  refine ⟨funext fun x => ?_, fun x => ?_⟩
  · simp only [FDOM, DRESTRICT, INTER]; by_cases h : r x <;> simp [h]
  · simp only [FDOM, DRESTRICT, INTER, FAPPLY, IN, FEMPTY]; by_cases h : r x <;> cases h' : f.look x <;> simp [h]
@[hol_ss] theorem COMPL_app {α : Type} (s : HOL.set α) (x : α) : COMPL s x = ¬s x := rfl
theorem FRANGE_FUPDATE {α β : Type} [Nonempty β] (f : fmap α β) (x : α) (y : β) : FRANGE (FUPDATE f (x, y)) = INSERT y (FRANGE (DRESTRICT f (COMPL (INSERT x EMPTY)))) := by
  funext z; refine propext ⟨?_, ?_⟩
  · rintro ⟨w, h, rfl⟩; by_cases e : w = x
    · left; simp [FAPPLY, FUPDATE, e]
    · right; exact ⟨w, by simpa [FDOM, FUPDATE, DRESTRICT, COMPL, INSERT, EMPTY, e] using h, by simp [FAPPLY, FUPDATE, DRESTRICT, COMPL, INSERT, EMPTY, e]⟩
  · rintro (rfl | ⟨w, h, rfl⟩)
    · exact ⟨x, by simp [FDOM, FUPDATE], by simp [FAPPLY, FUPDATE]⟩
    · have e : w ≠ x := by rintro rfl; simp [FDOM, DRESTRICT, COMPL, INSERT] at h
      exact ⟨w, by simpa [FDOM, FUPDATE, DRESTRICT, COMPL, INSERT, EMPTY, e] using h, by simp [FAPPLY, FUPDATE, DRESTRICT, COMPL, INSERT, EMPTY, e]⟩
theorem SUBMAP_DEF {α β : Type} [Nonempty β] (f g : fmap α β) : SUBMAP f g = ∀ x, IN x (FDOM f) → IN x (FDOM g) ∧ FAPPLY f x = FAPPLY g x := rfl
@[hol_ss] theorem SUBMAP_REFL {α β : Type} [Nonempty β] (f : fmap α β) : SUBMAP f f := fun _ h => ⟨h, rfl⟩
theorem SUBMAP_TRANS {α β : Type} [Nonempty β] (f g h : fmap α β) : SUBMAP f g ∧ SUBMAP g h → SUBMAP f h := fun ⟨a, b⟩ x hx => by
  have ⟨h1, h2⟩ := a x hx; have ⟨h3, h4⟩ := b x h1; exact ⟨h3, h2.trans h4⟩
theorem FUNION_DEF {α β : Type} [Nonempty β] (f g : fmap α β) : FDOM (FUNION f g) = UNION (FDOM f) (FDOM g) ∧ ∀ x, FAPPLY (FUNION f g) x = if IN x (FDOM f) then FAPPLY f x else FAPPLY g x := by
  refine ⟨funext fun x => ?_, fun x => ?_⟩
  · simp only [FDOM, FUNION, UNION]; cases f.look x <;> simp
  · simp only [FDOM, FUNION, FAPPLY, IN]; cases f.look x <;> simp
theorem heap_map1_def {α β : Type} (heap : List (gc_shared.heap_element α β)) : gc_shared.heap_map1 heap = fun a => FAPPLY (gc_shared.heap_map 0 heap) a := rfl
@[hol_ss] theorem APPEND_ONE {α : Type} (xs zs : List α) (y : α) : (xs ++ [y]) ++ zs = xs ++ y :: zs := by simp
@[hol_ss] theorem FDOM_FUNION_app {α β : Type} (f g : fmap α β) (x : α) : FDOM (FUNION f g) x = (FDOM f x ∨ FDOM g x) := by
  simp only [FDOM, FUNION]; cases f.look x <;> simp
theorem FDOM_FINITE {α β : Type} (f : fmap α β) : FINITE (FDOM f) := by
  obtain ⟨l, h⟩ := f.finite; exact Hol4Base.FINITE_sub (of_eq_true (Hol4Base.FINITE_LIST_TO_SET l)) _ h
theorem BIJ_UPDATE {α β : Type} (f : α → β) (s : HOL.set α) (t : HOL.set β) (x : α) (y : β) : BIJ f s t ∧ ¬IN x s ∧ ¬IN y t → BIJ (UPDATE x y f) (INSERT x s) (INSERT y t) := by
  rintro ⟨⟨⟨h1, h2⟩, _, h3⟩, hx, hy⟩; simp only [IN] at *
  have e : ∀ z, s z → UPDATE x y f z = f z := fun z hz => if_neg fun (e : x = z) => hx (e ▸ hz)
  have ex : UPDATE x y f x = y := if_pos rfl
  have m : ∀ z, INSERT x s z → INSERT y t (UPDATE x y f z) := by
    rintro z (rfl | hz)
    · exact .inl ex
    · rw [e z hz]; exact .inr (h1 z hz)
  refine ⟨⟨m, ?_⟩, m, ?_⟩
  · rintro a b (rfl | ha) (rfl | hb) hab
    · rfl
    · rw [ex, e b hb] at hab; exact absurd (hab ▸ h1 b hb) hy
    · rw [ex, e a ha] at hab; exact absurd (hab ▸ h1 a ha) hy
    · rw [e a ha, e b hb] at hab; exact h2 a b ha hb hab
  · rintro z (rfl | hz)
    · exact ⟨x, .inl rfl, ex⟩
    · obtain ⟨w, hw, rfl⟩ := h3 z hz; exact ⟨w, .inr hw, e w hw⟩
theorem RTC_SINGLE {α : Type} (R : α → α → Prop) (x y : α) : R x y → RTC R x y := fun h => .step _ _ _ h (.refl _)
theorem RTC_CASES_RTC_TWICE {α : Type} (R : α → α → Prop) (x y : α) : RTC R x y = ∃ u, RTC R x u ∧ RTC R u y := by
  refine propext ⟨fun h => ⟨x, .refl _, h⟩, ?_⟩
  rintro ⟨u, h, k⟩; induction h with | refl => exact k | step a b c h _ ih => exact .step _ _ _ h (ih k)
theorem PAIR {α β : Type} (x : α × β) : (x.1, x.2) = x := rfl
theorem RTC_INDUCT {α : Type} (R P : α → α → Prop) : (∀ x, P x x) ∧ (∀ x y z, R x y ∧ P y z → P x z) → ∀ x y, RTC R x y → P x y := by
  rintro ⟨h, k⟩ x y r; induction r with | refl => exact h _ | step a b c r _ ih => exact k _ _ _ ⟨r, ih⟩
theorem SUBSET_FINITE {α : Type} (s : HOL.set α) : FINITE s → ∀ t, SUBSET t s → FINITE t := Hol4Base.FINITE_sub
@[hol_ss] theorem FINITE_UNION {α : Type} (s t : HOL.set α) : FINITE (UNION s t) = (FINITE s ∧ FINITE t) := by
  refine propext ⟨fun h => ⟨Hol4Base.FINITE_sub h _ fun _ => .inl, Hol4Base.FINITE_sub h _ fun _ => .inr⟩, ?_⟩
  rintro ⟨h, k⟩; induction h with
  | empty => exact Hol4Base.FINITE_sub k _ fun x hx => hx.resolve_left id
  | insert e s _ ih => exact Hol4Base.FINITE_sub (.insert e _ ih) _ fun x hx => or_assoc.mp hx
@[hol_ss] theorem IMAGE_FINITE {α β : Type} (f : α → β) (s : HOL.set α) : FINITE s → FINITE (IMAGE f s) := by
  intro h; induction h with
  | empty => exact Hol4Base.FINITE_sub .empty _ fun x ⟨_, _, h⟩ => h.elim
  | insert e s _ ih => exact Hol4Base.FINITE_sub (.insert (f e) _ ih) _ fun x ⟨y, h, k⟩ => k.elim (fun k => .inl (k ▸ h)) fun k => .inr ⟨y, h, k⟩
@[hol_ss] theorem FINITE_FDOM {α β : Type} (f : fmap α β) : FINITE (FDOM f) = True := eq_true (FDOM_FINITE f)
@[hol_ss] theorem FDOM_FUN_FMAP {α β : Type} (f : α → β) (P : HOL.set α) : FINITE P → FDOM (FUN_FMAP f P) = P := by
  intro h; funext x; simp only [FDOM, FUN_FMAP, h]; by_cases k : P x <;> simp [k]
theorem FUN_FMAP_DEF {α β : Type} [Nonempty β] (f : α → β) (P : HOL.set α) : FINITE P → FDOM (FUN_FMAP f P) = P ∧ ∀ x, IN x P → FAPPLY (FUN_FMAP f P) x = f x := by
  intro h; refine ⟨FDOM_FUN_FMAP f P h, fun x k => ?_⟩; have k : P x := k; simp [FAPPLY, FUN_FMAP, h, k]
theorem FILTER_EQ_NIL {α : Type} (p : α → Prop) (l : List α) : (FILTER p l = []) = EVERY (fun x => ¬p x) l := by
  induction l with | nil => simp [FILTER, EVERY] | cons a t ih => simp only [FILTER, EVERY, ← ih]; by_cases h : p a <;> simp [h, FILTER]
theorem IS_PREFIX_APPEND {α : Type} (a b : List α) : isPREFIX a b = ∃ l, b = a ++ l := by
  induction a generalizing b with
  | nil => simp [isPREFIX]
  | cons x a ih => cases b with
    | nil => simp [isPREFIX]
    | cons y b => simp only [isPREFIX, ih, List.cons_append, List.cons.injEq]; exact propext ⟨fun ⟨h, l, k⟩ => ⟨l, h.symm, k⟩, fun ⟨l, h, k⟩ => ⟨h.symm, l, k⟩⟩
theorem ADD_CLAUSES (m n : Nat) : 0 + m = m ∧ m + 0 = m ∧ m + 1 + n = m + n + 1 ∧ m + (n + 1) = m + n + 1 := by omega
theorem DISJ_EQ_IMP (a b : Prop) : (a ∨ b) = (¬a → b) := by by_cases h : a <;> simp [h]
end Hol4Facts
