import CakeML.Hol4.Easy
import CakeML.Aux.PartA.Spt
import CakeML.Aux.M12PartC.Tree
import CakeML.Prelude.M18Library
import CakeML.Prelude.M19Library
import CakeML.Prelude.IntBitwise
open scoped Hol4
/-! Facts of HOL4's library about words, integers, bits, division, sparse trees and lists, under their HOL4 names.
The statements come from HOL4's own theorems. -/
open Classical HOL
set_option autoImplicit false
namespace Hol4Facts
-- finite_map
theorem FUPDATE_COMMUTES : ∀ {α β : Type} (x : fmap α β) (y : α) (z : β) (u : α) (v : β), ¬y = u → FUPDATE (FUPDATE x (y, z)) (u, v) = FUPDATE (FUPDATE x (u, v)) (y, z) := by
  intro α β x y z u v h
  apply Aux.fmap_ext; intro a
  simp only [FUPDATE]
  by_cases h1 : a = u <;> by_cases h2 : a = y <;> simp_all
-- finite_map
theorem IN_FRANGE : ∀ {α β : Type} [_i : Nonempty β] (x : fmap α β) (y : β), IN y (FRANGE x) = ∃ (z : α), IN z (FDOM x) ∧ FAPPLY x z = y := by intros; rfl
-- finite_map
theorem SUBMAP_FUPDATE_EQN : ∀ {α β : Type} [_i : Nonempty β] (x : fmap α β) (y : α) (z : β), SUBMAP x (FUPDATE x (y, z)) = (¬IN y (FDOM x) ∨ FAPPLY x y = z ∧ IN y (FDOM x)) := by
  intro α β _ x y z
  apply propext
  have key : ∀ a, FDOM (FUPDATE x (y, z)) a ↔ a = y ∨ FDOM x a := by
    intro a; by_cases h : a = y <;> simp [FDOM, FUPDATE, h]
  have val : ∀ a, FAPPLY (FUPDATE x (y, z)) a = if a = y then z else FAPPLY x a := by
    intro a; by_cases h : a = y <;> simp [FAPPLY, FUPDATE, h]
  unfold SUBMAP IN
  constructor
  · intro h
    by_cases hy : FDOM x y
    · have := (h y hy).2; rw [val, if_pos rfl] at this; exact Or.inr ⟨this, hy⟩
    · exact Or.inl hy
  · intro h a ha
    refine ⟨(key a).2 (Or.inr ha), ?_⟩
    rw [val]
    split
    · next e =>
      subst e
      rcases h with h | h
      · exact absurd ha h
      · exact h.1
    · rfl
-- finite_map
theorem fmap_EXT : ∀ {α β : Type} [_i : Nonempty β] (x y : fmap α β), (x = y) = (FDOM x = FDOM y ∧ ∀ (z : α), IN z (FDOM x) → FAPPLY x z = FAPPLY y z) := by
  intro α β _ x y
  apply propext
  constructor
  · rintro rfl; exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨hd, hv⟩
    apply Aux.fmap_ext; intro a
    have h1 : (x.look a).isSome = (y.look a).isSome := by rw [Bool.eq_iff_iff]; exact Iff.of_eq (congrFun hd a)
    have h2 := hv a
    simp only [IN, FDOM, FAPPLY] at h2
    cases hx : x.look a <;> cases hy : y.look a <;> simp_all
-- option
theorem IS_SOME_DEF : ∀ {α : Type}, (∀ (x : α), IS_SOME (some x) = True) ∧ IS_SOME (none : Option α) = False := by intro α; exact ⟨fun _ => rfl, rfl⟩
-- option
theorem OPTION_MAP2_DEF : ∀ {α β : Type} [_i : Nonempty β] {γ : Type} [_i1 : Nonempty γ] (f : β → γ → α) (x : Option β) (y : Option γ),
  OPTION_MAP2 f x y = if IS_SOME x ∧ IS_SOME y then some (f (THE x) (THE y)) else none := by
  intro α β _ γ _ f x y
  cases x <;> cases y <;> simp [OPTION_MAP2, IS_SOME, THE]
-- option
theorem OPTION_MAP2_THM : ∀ {α β γ : Type} (f : β → γ → α) (x : β) (y : γ),
  OPTION_MAP2 f (some x) (some y) = some (f x y) ∧
    OPTION_MAP2 f (some x) none = none ∧ OPTION_MAP2 f none (some y) = none ∧ OPTION_MAP2 f none none = none := by intros; exact ⟨rfl, rfl, rfl, rfl⟩
-- option
theorem OPTION_MAP_DEF : ∀ {α β : Type}, (∀ (f : α → β) (x : α), OPTION_MAP f (some x) = some (f x)) ∧ ∀ (f : α → β), OPTION_MAP f none = none := by intro α β; exact ⟨fun _ _ => rfl, fun _ => rfl⟩
-- relation
theorem RTC_CASES1 : ∀ {α : Type} (f : α → α → Prop) (x y : α), RTC f x y = (x = y ∨ ∃ (z : α), f x z ∧ RTC f z y) := by
  intro α f x y
  apply propext
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | step _ z _ a b => exact Or.inr ⟨z, a, b⟩
  · rintro (rfl | ⟨z, a, b⟩)
    · exact .refl _
    · exact .step _ _ _ a b
-- relation
theorem RTC_RULES : ∀ {α : Type} (f : α → α → Prop), (∀ (x : α), RTC f x x) ∧ ∀ (x y z : α), f x y ∧ RTC f y z → RTC f x z := by intro α f; exact ⟨.refl, fun x y z h => .step x y z h.1 h.2⟩
-- relation
theorem RTC_TRANS : ∀ {α : Type} (f : α → α → Prop) (x y z : α), RTC f x y ∧ RTC f y z → RTC f x z := by
  intro α f x y z ⟨h1, h2⟩
  induction h1 with
  | refl => exact h2
  | step a b c h _ ih => exact .step _ _ _ h (ih h2)
-- sorting
theorem CONS_PERM : ∀ {α : Type} (x : α) (l l₁ l₂ : List α), PERM l (APPEND l₁ l₂) → PERM (x :: l) (APPEND l₁ (x :: l₂)) := by
  intro α x l l₁ l₂ h
  rw [Aux.PERM_iff] at *
  exact (h.cons x).trans List.perm_middle.symm
-- sorting
theorem PERM_CONG : ∀ {α : Type} (l l₁ l₂ l₃ : List α), PERM l l₂ ∧ PERM l₁ l₃ → PERM (APPEND l l₁) (APPEND l₂ l₃) := by
  intro α l l₁ l₂ l₃ h
  simp only [Aux.PERM_iff] at *
  exact h.1.append h.2
-- sorting
theorem PERM_CONS_EQ_APPEND : ∀ {α : Type} (l l₁ : List α) (x : α), PERM (x :: l) l₁ = ∃ (l₂ : List α), ∃ (l₃ : List α), l₁ = APPEND l₂ (x :: l₃) ∧ PERM l (APPEND l₂ l₃) := by
  intro α l l₁ x
  apply propext
  simp only [Aux.PERM_iff]
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := List.append_of_mem (h.subset List.mem_cons_self)
    exact ⟨a, b, rfl, (h.trans List.perm_middle).cons_inv⟩
  · rintro ⟨a, b, rfl, h⟩
    exact (h.cons x).trans List.perm_middle.symm
-- sorting
theorem PERM_IND : ∀ {α : Type} (f : List α → List α → Prop),
  (f [] [] ∧
      (∀ (x : α) (l l₁ : List α), f l l₁ → f (x :: l) (x :: l₁)) ∧
        (∀ (x y : α) (l l₁ : List α), f l l₁ → f (x :: y :: l) (y :: x :: l₁)) ∧ ∀ (l l₁ l₂ : List α), f l l₁ ∧ f l₁ l₂ → f l l₂) →
    ∀ (l l₁ : List α), PERM l l₁ → f l l₁ := by
  intro α f ⟨h0, h1, h2, h3⟩ l l₁ h
  have r : ∀ l : List α, f l l := by
    intro l; induction l with
    | nil => exact h0
    | cons a l ih => exact h1 _ _ _ ih
  rw [Aux.PERM_iff] at h
  induction h with
  | nil => exact h0
  | cons a _ ih => exact h1 _ _ _ ih
  | swap a b l => exact h2 _ _ _ _ (r l)
  | trans _ _ i1 i2 => exact h3 _ _ _ ⟨i1, i2⟩
-- sorting
theorem PERM_MONO : ∀ {α : Type} (l l₁ : List α) (x : α), PERM l l₁ → PERM (x :: l) (x :: l₁) := by
  intro α l l₁ x h
  rw [Aux.PERM_iff] at *; exact h.cons x
-- sorting
theorem PERM_SYM : ∀ {α : Type} (l l₁ : List α), PERM l l₁ = PERM l₁ l := by
  intro α l l₁
  apply propext; simp only [Aux.PERM_iff]; exact ⟨.symm, .symm⟩
-- sorting
theorem PERM_TRANS : ∀ {α : Type} (l l₁ l₂ : List α), PERM l l₁ ∧ PERM l₁ l₂ → PERM l l₂ := by
  intro α l l₁ l₂ h
  simp only [Aux.PERM_iff] at *; exact h.1.trans h.2
-- sorting
theorem SORTED_APPEND : ∀ {α : Type} (f : α → α → Prop) (l l₁ : List α),
  transitive f → SORTED f (APPEND l l₁) = (SORTED f l ∧ SORTED f l₁ ∧ ∀ (x y : α), IN x (LIST_TO_SET l) → IN y (LIST_TO_SET l₁) → f x y) := by
  intro α f l l₁ ht
  have key : ∀ l : List α, SORTED f l ↔ l.Pairwise f := by
    intro l
    induction l with
    | nil => simp [SORTED]
    | cons a l ih =>
      cases l with
      | nil => simp [SORTED]
      | cons b l =>
        simp only [SORTED, ih, List.pairwise_cons (a := a)]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun c hc => ?_, h2⟩
          rcases List.mem_cons.1 hc with rfl | hc
          · exact h1
          · exact ht _ _ _ h1 ((List.pairwise_cons.1 h2).1 c hc)
        · rintro ⟨h1, h2⟩; exact ⟨h1 b List.mem_cons_self, h2⟩
  apply propext
  show SORTED f (l ++ l₁) ↔ _
  simp only [key, List.pairwise_append]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, fun x y hx hy => c x hx y hy⟩, fun ⟨a, b, c⟩ => ⟨a, b, fun x hx y hy => c x y hx hy⟩⟩
-- sptree
theorem ALOOKUP_toAList : ∀ {α : Type} (x : spt α) (n : Nat), ALOOKUP (sptree.toAList x) n = sptree.lookup n x := by intro α x n; exact Aux.M12PartC.alookup_toAList x n
-- sptree
theorem FINITE_domain : ∀ {α : Type} (x : spt α), FINITE (sptree.domain x) := by
  intro α x
  obtain ⟨L, h⟩ := Aux.keys_list x
  exact Aux.FINITE_of_list L _ fun k => by rw [h, Aux.domain_iff]
-- sptree
theorem MEM_toAList : ∀ {α : Type} (x : spt α) (n : Nat) (y : α), IN (n, y) (LIST_TO_SET (sptree.toAList x)) = (sptree.lookup n x = some y) := by intro α x n y; exact propext (Aux.M12PartC.mem_toAList x n y)
-- sptree
theorem MEM_toList : ∀ {α : Type} (x : α) (y : spt α), IN x (LIST_TO_SET (sptree.toList y)) = ∃ (n : Nat), sptree.lookup n y = some x := by intro α x y; exact propext (Aux.mem_toList y x)
-- sptree
theorem delete_fail : ∀ {α : Type} (n : Nat) (x : spt α), sptree.wf x → (¬IN n (sptree.domain x)) = (sptree.delete n x = x) := by
  intro α n x h
  apply propext
  unfold IN
  rw [Aux.domain_iff]
  constructor
  · intro hn
    apply Aux.M3PartA.tree_eq_of_lookup (Aux.M3PartA.wf_delete _ _ h) h
    intro k
    rw [Aux.lookup_delete]
    split
    · next e =>
      subst e
      cases hl : sptree.lookup k x with
      | none => rfl
      | some v => exact absurd ⟨v, hl⟩ hn
    · rfl
  · intro e ⟨v, hv⟩
    rw [← e, Aux.lookup_delete, if_pos rfl] at hv
    cases hv
-- sptree
theorem domain_fromAList : ∀ {α : Type} (l : List (Nat × α)), sptree.domain (sptree.fromAList l) = LIST_TO_SET (MAP Prod.fst l) := by intro α l; funext k; exact propext (Aux.M12PartC.domain_fromAList l k)
-- sptree
theorem domain_inter : ∀ {α β : Type} (x : spt α) (y : spt β), sptree.domain (sptree.inter x y) = INTER (sptree.domain x) (sptree.domain y) := by
  intro α β x y; funext k; apply propext
  show _ ↔ (sptree.domain x k ∧ sptree.domain y k)
  simp only [Aux.domain_iff, Aux.lookup_inter]
  cases sptree.lookup k y <;> simp
-- sptree
theorem domain_list_insert : ∀ (l : List Nat) (n : Nat) (x : spt Unit), IN n (sptree.domain (sptree.list_insert l x)) = (IN n (LIST_TO_SET l) ∨ IN n (sptree.domain x)) := by
  intro l n x
  apply propext
  show sptree.domain (sptree.list_insert l x) n ↔ (n ∈ l ∨ sptree.domain x n)
  induction l generalizing x with
  | nil => simp [sptree.list_insert]
  | cons a l ih =>
    rw [sptree.list_insert, ih, Aux.domain_iff, Aux.domain_iff, Aux.lookup_insert, List.mem_cons]
    by_cases h : n = a <;> simp [h]
-- sptree
theorem lookup_mk_wf : ∀ {α : Type} (n : Nat) (x : spt α), sptree.lookup n (sptree.mk_wf x) = sptree.lookup n x := by
  intro α n x
  induction x generalizing n with
  | LN => rfl
  | LS a => rfl
  | BN a b iha ihb =>
    rcases Aux.key_cases n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [sptree.mk_wf, Aux.lookup_mk_BN, Aux.lookup_BN_zero, Aux.lookup_BN_odd, Aux.lookup_BN_even, iha, ihb]
  | BS a v b iha ihb =>
    rcases Aux.key_cases n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [sptree.mk_wf, Aux.lookup_mk_BS, Aux.lookup_BS_zero, Aux.lookup_BS_odd, Aux.lookup_BS_even, iha, ihb]
-- sptree
theorem domain_mk_wf : ∀ {α : Type} (x : spt α), sptree.domain (sptree.mk_wf x) = sptree.domain x := by
  intro α x; funext k; apply propext
  rw [Aux.domain_iff, Aux.domain_iff, lookup_mk_wf]
-- sptree
theorem domain_union : ∀ {α : Type} (x y : spt α), sptree.domain (sptree.union x y) = UNION (sptree.domain x) (sptree.domain y) := by intro α x y; funext k; exact propext (Aux.M12PartC.domain_union x y k)
-- sptree
theorem fromAList_toAList : ∀ {α : Type} (x : spt α), sptree.wf x → sptree.fromAList (sptree.toAList x) = x := by
  intro α x h
  apply Aux.M3PartA.tree_eq_of_lookup (Aux.M12PartC.wf_fromAList _) h
  intro k
  rw [Aux.lookup_fromAList, Aux.M12PartC.alookup_toAList]
-- sptree
theorem insert_shadow : ∀ {α : Type} (x : spt α) (n : Nat) (y z : α), sptree.insert n y (sptree.insert n z x) = sptree.insert n y x := by
  intro α x n y z
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rcases Aux.key_cases n with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    cases x <;> simp only [Aux.insert_zero, Aux.insert_odd, Aux.insert_even] <;>
    rw [ih a (by omega)]
-- sptree
theorem insert_swap : ∀ {α : Type} (x : spt α) (n : Nat) (y : α) (m : Nat) (z : α),
  ¬n = m → sptree.insert n y (sptree.insert m z x) = sptree.insert m z (sptree.insert n y x) := by
  intro α x n y m z h
  induction n using Nat.strongRecOn generalizing m x with
  | ind n ih =>
    have ih' : ∀ j < n, ∀ (x : spt α) (i : Nat), j ≠ i →
        sptree.insert j y (sptree.insert i z x) = sptree.insert i z (sptree.insert j y x) :=
      fun j hj x i h => ih j hj x i h
    rcases Aux.key_cases n with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Aux.key_cases m with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    first
    | exact absurd rfl h
    | (cases x <;> simp only [Aux.insert_zero, Aux.insert_odd, Aux.insert_even] <;>
        rw [ih' a (by omega) _ b (by omega)])
    | (cases x <;> simp only [Aux.insert_zero, Aux.insert_odd, Aux.insert_even])
-- sptree
theorem insert_insert : ∀ {α : Type} (n m : Nat) (x y : α) (z : spt α),
  sptree.insert n x (sptree.insert m y z) = if n = m then sptree.insert n x z else sptree.insert m y (sptree.insert n x z) := by
  intro α n m x y z
  split
  · next h => subst h; exact insert_shadow z n x y
  · next h => exact insert_swap z n x m y h
-- sptree
theorem insert_unchanged : ∀ {α : Type} (x : α) (y : spt α) (n : Nat), sptree.lookup n y = some x → sptree.insert n x y = y := by
  intro α x y n h
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    rcases Aux.key_cases n with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    cases y <;>
    simp only [Aux.lookup_LN, Aux.lookup_LS_zero, Aux.lookup_LS_odd, Aux.lookup_LS_even, Aux.lookup_BN_zero,
      Aux.lookup_BN_odd, Aux.lookup_BN_even, Aux.lookup_BS_zero, Aux.lookup_BS_odd, Aux.lookup_BS_even,
      reduceCtorEq, Option.some.injEq] at h <;>
    simp only [Aux.insert_zero, Aux.insert_odd, Aux.insert_even] <;>
    first
    | rw [h]
    | rw [ih a (by omega) _ h]
-- sptree
theorem lookup_fromList : ∀ {α : Type} [_i : Nonempty α] (l : List α) (n : Nat), sptree.lookup n (sptree.fromList l) = if n < LENGTH l then some (EL n l) else none := by
  intro α _ l n
  rw [Aux.lookup_fromList]
  have el : ∀ (l : List α) (n : Nat) (h : n < l.length), EL n l = l[n] := by
    intro l n
    induction n generalizing l with
    | zero => intro h; cases l with
      | nil => simp at h
      | cons a l => rfl
    | succ n ih => intro h; cases l with
      | nil => simp at h
      | cons a l => exact ih l (by simpa using h)
  show _ = if n < l.length then _ else _
  split
  · next h => rw [el l n h]; exact List.getElem?_eq_getElem h
  · next h => exact List.getElem?_eq_none (by omega)
-- sptree
theorem lookup_ind : ∀ {α : Type} (f : Nat → spt α → Prop),
  ((∀ (n : Nat), f n LN) ∧
      (∀ (n : Nat) (x : α), f n (LS x)) ∧
        (∀ (n : Nat) (x y : spt α), (¬n = 0 → f ((n - 1) / 2) (if EVEN n then x else y)) → f n (BN x y)) ∧
          ∀ (n : Nat) (x : spt α) (y : α) (z : spt α), (¬n = 0 → f ((n - 1) / 2) (if EVEN n then x else z)) → f n (BS x y z)) →
    ∀ (n : Nat) (x : spt α), f n x := by
  intro α f ⟨h1, h2, h3, h4⟩ n x
  induction x generalizing n with
  | LN => exact h1 n
  | LS a => exact h2 n a
  | BN a b iha ihb =>
    exact h3 n a b fun _ => by split <;> first | exact iha _ | exact ihb _
  | BS a v b iha ihb =>
    exact h4 n a v b fun _ => by split <;> first | exact iha _ | exact ihb _
-- sptree
theorem size_delete : ∀ {α : Type} (n : Nat) (x : spt α), sptree.size (sptree.delete n x) = if sptree.lookup n x = none then sptree.size x else sptree.size x - 1 := by
  intro α n x
  have bn : ∀ a b : spt α, sptree.size (sptree.mk_BN a b) = sptree.size a + sptree.size b := by
    intro a b; cases a <;> cases b <;> simp [sptree.mk_BN, sptree.size]
  have bs : ∀ (a : spt α) v b, sptree.size (sptree.mk_BS a v b) = sptree.size a + sptree.size b + 1 := by
    intro a v b; cases a <;> cases b <;> simp [sptree.mk_BS, sptree.size]
  have pos : ∀ (t : spt α) k v, sptree.lookup k t = some v → 0 < sptree.size t := by
    intro t
    induction t with
    | LN => simp [Aux.lookup_LN]
    | LS a => simp [sptree.size]
    | BN a b iha ihb =>
      intro k v h
      rcases Aux.key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        simp only [Aux.lookup_BN_zero, Aux.lookup_BN_odd, Aux.lookup_BN_even, reduceCtorEq] at h
      · have := ihb _ _ h; simp only [sptree.size]; omega
      · have := iha _ _ h; simp only [sptree.size]; omega
    | BS a x b => intros; simp [sptree.size]
  induction x generalizing n with
  | LN => simp [sptree.delete, Aux.lookup_LN]
  | LS a =>
    rcases Aux.key_cases n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [Aux.delete_zero, Aux.delete_odd, Aux.delete_even, Aux.lookup_LS_zero, Aux.lookup_LS_odd, Aux.lookup_LS_even, sptree.size]
  | BN a b iha ihb =>
    rcases Aux.key_cases n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [Aux.delete_zero, Aux.delete_odd, Aux.delete_even, Aux.lookup_BN_zero, Aux.lookup_BN_odd,
      Aux.lookup_BN_even, bn, sptree.size, if_true]
    · rw [ihb j]; split
      · rfl
      · next h =>
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
        have := pos _ _ _ hv; omega
    · rw [iha j]; split
      · rfl
      · next h =>
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
        have := pos _ _ _ hv; omega
  | BS a x b iha ihb =>
    rcases Aux.key_cases n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [Aux.delete_zero, Aux.delete_odd, Aux.delete_even, Aux.lookup_BS_zero, Aux.lookup_BS_odd,
      Aux.lookup_BS_even, bs, sptree.size, reduceCtorEq, if_false]
    · omega
    · rw [ihb j]; split
      · rfl
      · next h =>
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
        have := pos _ _ _ hv; omega
    · rw [iha j]; split
      · rfl
      · next h =>
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
        have := pos _ _ _ hv; omega
-- sptree
theorem spt_eq_thm : ∀ {α : Type} (x y : spt α), sptree.wf x ∧ sptree.wf y → (x = y) = ∀ (n : Nat), sptree.lookup n x = sptree.lookup n y := by
  intro α x y h
  apply propext
  exact ⟨fun e _ => e ▸ rfl, Aux.M3PartA.tree_eq_of_lookup h.1 h.2⟩
-- sptree
theorem subspt_lookup : ∀ {α : Type} (x y : spt α), sptree.subspt x y = ∀ (n : Nat) (z : α), sptree.lookup n x = some z → sptree.lookup n y = some z := by
  intro α x y
  apply propext
  constructor
  · have child (u : spt α) (k : Nat) :
        sptree.lookup k (sptree.spt_left u) = sptree.lookup (2*k+2) u ∧
        sptree.lookup k (sptree.spt_right u) = sptree.lookup (2*k+1) u := by
      cases u <;> simp [sptree.spt_left, sptree.spt_right, Aux.lookup_LN, Aux.lookup_LS_even,
        Aux.lookup_LS_odd, Aux.lookup_BN_even, Aux.lookup_BN_odd, Aux.lookup_BS_even, Aux.lookup_BS_odd]
    have cen (u : spt α) : sptree.lookup 0 u = sptree.spt_center u := by
      cases u <;> simp [sptree.lookup, sptree.spt_center]
    induction x generalizing y with
    | LN => simp [Aux.lookup_LN]
    | LS a =>
      intro h k v hk
      rcases Aux.key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        simp only [Aux.lookup_LS_zero, Aux.lookup_LS_odd, Aux.lookup_LS_even, reduceCtorEq] at hk
      rw [cen, ← hk]; exact h
    | BN a b iha ihb =>
      intro h k v hk
      rcases Aux.key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        simp only [Aux.lookup_BN_zero, Aux.lookup_BN_odd, Aux.lookup_BN_even, reduceCtorEq] at hk
      · rw [← (child y j).2]; exact ihb _ h.2 _ _ hk
      · rw [← (child y j).1]; exact iha _ h.1 _ _ hk
    | BS a w b iha ihb =>
      intro h k v hk
      rcases Aux.key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        simp only [Aux.lookup_BS_zero, Aux.lookup_BS_odd, Aux.lookup_BS_even] at hk
      · rw [cen, ← hk]; exact h.1
      · rw [← (child y j).2]; exact ihb _ h.2.2 _ _ hk
      · rw [← (child y j).1]; exact iha _ h.2.1 _ _ hk
  · exact Aux.M12PartC.subspt_of x y
-- sptree
theorem subspt_refl : ∀ {α : Type} (x : spt α), sptree.subspt x x := by
  intro α x
  exact Aux.M12PartC.subspt_of x x fun _ _ h => h
-- sptree
theorem toListA_append : ∀ {α : Type} (x : spt α) (l : List α), sptree.toListA l x = APPEND (sptree.toListA [] x) l := by
  intro α x l
  show _ = _ ++ l
  have key : ∀ (x : spt α) (a b : List α), sptree.toListA (a ++ b) x = sptree.toListA a x ++ b := by
    intro x
    induction x with
    | LN => intros; rfl
    | LS v => intros; rfl
    | BN p q ihp ihq => intros; simp only [sptree.toListA, ihq, ihp]
    | BS p v q ihp ihq => intros; simp only [sptree.toListA, ihq, ← List.cons_append, ihp]
  simpa using key x [] l
-- sptree
theorem wf_delete : ∀ {α : Type} (x : spt α) (n : Nat), sptree.wf x → sptree.wf (sptree.delete n x) := by intro α x n h; exact Aux.M3PartA.wf_delete x n h
-- sptree
theorem wf_fromAList : ∀ {α : Type} (l : List (Nat × α)), sptree.wf (sptree.fromAList l) := by intro α l; exact Aux.M12PartC.wf_fromAList l
-- sptree
theorem wf_insert : ∀ {α : Type} (n : Nat) (x : α) (y : spt α), sptree.wf y → sptree.wf (sptree.insert n x y) := by intro α n x y h; exact Aux.M3PartA.wf_insert x n y h
-- sptree
theorem wf_inter : ∀ {α β : Type} (x : spt α) (y : spt β), sptree.wf (sptree.inter x y) := by intro α β x y; exact Aux.M12PartC.wf_inter x y
-- sptree
theorem wf_mk_wf : ∀ {α : Type} (x : spt α), sptree.wf (sptree.mk_wf x) := by
  intro α x
  induction x with
  | LN => trivial
  | LS a => trivial
  | BN a b iha ihb => exact Aux.M12PartC.wf_mk_BN iha ihb
  | BS a v b iha ihb => exact Aux.M12PartC.wf_mk_BS iha ihb
-- sptree
theorem wf_union : ∀ {α : Type} (x y : spt α), sptree.wf x ∧ sptree.wf y → sptree.wf (sptree.union x y) := by
  intro α x y ⟨hs, ht⟩
  have e : ∀ s t : spt α, sptree.union s t = LN ↔ s = LN ∧ t = LN := by
    intro s t; cases s <;> cases t <;> simp [sptree.union]
  induction x generalizing y <;> cases y <;> simp_all [sptree.union, sptree.wf, sptree.isEmpty]
-- HOL4 marks these with `[simp]`
attribute [hol_ss] SUBMAP_FUPDATE_EQN OPTION_MAP2_THM OPTION_MAP_DEF FINITE_domain domain_inter lookup_mk_wf domain_mk_wf domain_union subspt_refl wf_inter wf_mk_wf
end Hol4Facts
