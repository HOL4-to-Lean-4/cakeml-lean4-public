import CakeML.Aux.M12PartC.Stack
import CakeML.Compiler.Backend.Semantics.StackSem
import CakeML.Basis.Pure.Mllist

/-! Lists, sorted association lists, bitmaps and words for `WordToStackProof`. -/

open Classical
noncomputable section
namespace Aux.M13PartL
open HOL

/-! ### LASTN -/

theorem lastn_drop {α : Type} (n : Nat) (l : List α) : LASTN n l = l.drop (l.length - n) := by
  unfold LASTN
  rw [List.reverse_take]
  simp

theorem lastn_cons_le {α : Type} (n : Nat) (x : α) (l : List α) (h : n ≤ l.length) :
    LASTN n (x :: l) = LASTN n l := by
  rw [lastn_drop, lastn_drop, List.length_cons, show l.length + 1 - n = (l.length - n) + 1 by omega,
    List.drop_succ_cons]

theorem lastn_all {α : Type} (n : Nat) (l : List α) (h : l.length ≤ n) : LASTN n l = l := by
  rw [lastn_drop, show l.length - n = 0 by omega, List.drop_zero]

theorem lastn_length {α : Type} (n : Nat) (l : List α) : (LASTN n l).length = min n l.length := by
  rw [lastn_drop, List.length_drop]; omega

/-! ### Sorted association lists -/

theorem sorted_pw {α : Type} (l : List (Nat × α)) :
    SORTED (fun x y : Nat × α => x.1 > y.1) l ↔ l.Pairwise (fun x y => x.1 > y.1) := by
  induction l with
  | nil => simp [SORTED]
  | cons a l ih =>
    rw [Aux.SORTED_cons, List.pairwise_cons, ih]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      intro y hy
      cases l with
      | nil => cases hy
      | cons b l =>
        have hb := h2 b rfl
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · have := (List.pairwise_cons.1 h1).1 y hy
          simp only at hb this ⊢
          omega
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      intro y hy
      cases l with
      | nil => cases hy
      | cons b l =>
        simp only [List.head?_cons, Option.some.injEq] at hy
        subst hy
        exact h1 _ (List.mem_cons_self ..)

theorem nodup_of_fst {α β : Type} {l : List (α × β)} (h : (l.map Prod.fst).Nodup) : l.Nodup :=
  List.nodup_iff_pairwise_ne.2 ((List.pairwise_map.1 (List.nodup_iff_pairwise_ne.1 h)).imp
    (fun h he => h (congrArg Prod.fst he)))

theorem pw_nodup {α : Type} {l : List (Nat × α)} (h : l.Pairwise (fun x y => x.1 > y.1)) :
    (l.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact h.imp (fun hab he => by omega)

theorem pw_perm_eq {α : Type} {l q : List (Nat × α)} (hl : l.Pairwise (fun x y => x.1 > y.1))
    (hq : q.Pairwise (fun x y => x.1 > y.1)) (hp : l.Perm q) : l = q := by
  induction l generalizing q with
  | nil => exact (List.nil_perm.1 hp).symm
  | cons a l ih =>
    cases q with
    | nil => exact absurd hp.length_eq (by simp)
    | cons b q =>
      have ha := hp.mem_iff.1 (List.mem_cons_self (a := a))
      have hb := hp.mem_iff.2 (List.mem_cons_self (a := b))
      have hab : a = b := by
        rcases List.mem_cons.1 ha with h | h
        · exact h
        · rcases List.mem_cons.1 hb with h' | h'
          · exact h'.symm
          · have h1 := (List.pairwise_cons.1 hl).1 b h'
            have h2 := (List.pairwise_cons.1 hq).1 a h
            omega
      subst hab
      rw [ih (List.pairwise_cons.1 hl).2 (List.pairwise_cons.1 hq).2 ((List.perm_cons a).1 hp)]

/-! ### key_val_compare and env_to_list -/

theorem word_le_total {α : Type} (a b : word α) : word_le a b ∨ word_le b a := by
  unfold word_le
  by_cases h : word_msb a <;> by_cases h' : word_msb b <;> simp [h, h'] <;> omega

theorem word_le_trans {α : Type} (a b c : word α) (h1 : word_le a b) (h2 : word_le b c) : word_le a c := by
  unfold word_le at *
  by_cases h : word_msb a <;> by_cases h' : word_msb b <;> by_cases h'' : word_msb c <;>
    simp_all <;> omega

theorem kvc_total {α : Type} : total (wordSem.key_val_compare (α := α)) := by
  intro x y
  obtain ⟨k, v⟩ := x
  obtain ⟨k', v'⟩ := y
  unfold wordSem.key_val_compare
  rcases Nat.lt_trichotomy k k' with h | rfl | h
  · right; left; exact h
  · cases v with
    | Word a =>
      cases v' with
      | Word b =>
        rcases word_le_total a b with h | h
        · left; right; exact ⟨rfl, h⟩
        · right; right; exact ⟨rfl, h⟩
      | Loc => left; right; exact ⟨rfl, trivial⟩
    | Loc a b =>
      cases v' with
      | Word => right; right; exact ⟨rfl, trivial⟩
      | Loc c d =>
        simp only [gt_iff_lt, Nat.lt_irrefl, false_or, true_and, ge_iff_le]
        omega
  · left; left; exact h

theorem kvc_trans {α : Type} : transitive (wordSem.key_val_compare (α := α)) := by
  intro x y z h1 h2
  obtain ⟨k, v⟩ := x
  obtain ⟨k', v'⟩ := y
  obtain ⟨k'', v''⟩ := z
  unfold wordSem.key_val_compare at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; simp only at *; omega
  · left; simp only at *; omega
  · left; simp only at *; omega
  · right
    refine ⟨h1.trans h2, ?_⟩
    cases v <;> cases v' <;> cases v'' <;> simp only at h1' h2' ⊢
    · exact word_le_trans _ _ _ h1' h2'
    · omega

theorem rearrange_id {α : Type} [Nonempty α] (xs : List α) :
    wordSem.list_rearrange (fun n => n) xs = xs := by
  unfold wordSem.list_rearrange
  split
  · rw [Aux.GENLIST_eq]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [Aux.EL_eq i xs h2]
  · rfl

theorem kvc_pw {α : Type} (l : List (Nat × wordSem.word_loc α))
    (hs : SORTED wordSem.key_val_compare l) (hn : (l.map Prod.fst).Nodup) :
    SORTED (fun x y : Nat × wordSem.word_loc α => x.1 > y.1) l := by
  rw [Aux.SORTED_iff] at hs ⊢
  intro i h
  rcases hs i h with h1 | ⟨h1, _⟩
  · exact h1
  · exfalso
    have := List.pairwise_iff_getElem.1 (List.nodup_iff_pairwise_ne.1 hn) i (i+1)
      (by simp; omega) (by simpa using h) (by omega)
    exact this (by simpa using h1)

theorem e2l_id {α : Type} (env : num_map (wordSem.word_loc α)) :
    wordSem.env_to_list env (fun _ n => n) =
      (mllist.sort wordSem.key_val_compare (sptree.toAList env), fun _ n => n) := by
  unfold wordSem.env_to_list
  simp only [rearrange_id]

theorem e2l_id_sorted {α : Type} (env : num_map (wordSem.word_loc α)) :
    SORTED (fun x y : Nat × wordSem.word_loc α => x.1 > y.1)
      (wordSem.env_to_list env (fun _ n => n)).1 := by
  apply kvc_pw
  · rw [e2l_id]
    exact mllist.sort_SORTED _ _ ⟨kvc_trans, kvc_total⟩
  · exact Aux.M12PartC.e2l_nodup env _

theorem e2l_fromAList {α : Type} (l : List (Nat × wordSem.word_loc α))
    (h : SORTED (fun x y : Nat × wordSem.word_loc α => x.1 > y.1) l) :
    (wordSem.env_to_list (sptree.fromAList l) (fun _ n => n)).1 = l := by
  have hp := (sorted_pw l).1 h
  apply pw_perm_eq ((sorted_pw _).1 (e2l_id_sorted _)) hp
  refine (Aux.M12PartC.e2l_perm _ _).trans ?_
  have hd := Aux.M12PartC.toAList_nodup (sptree.fromAList l)
  have hd' := pw_nodup hp
  apply (List.perm_ext_iff_of_nodup (nodup_of_fst hd) (nodup_of_fst hd')).2
  rintro ⟨k, v⟩
  rw [Aux.M12PartC.mem_toAList, Aux.lookup_fromAList, Aux.M12PartC.alookup_mem hd']

/-! ### sptree -/

theorem wf_alist_insert {α : Type} : ∀ (xs : List Nat) (ys : List α) (t : spt α),
    sptree.wf t → sptree.wf (sptree.alist_insert xs ys t) := by
  intro xs
  induction xs with
  | nil => intro ys t h; simpa [sptree.alist_insert] using h
  | cons x xs ih =>
    intro ys t h
    cases ys with
    | nil => simpa [sptree.alist_insert] using h
    | cons y ys =>
      simp only [sptree.alist_insert]
      exact Aux.M3PartA.wf_insert _ _ _ (ih _ _ h)

theorem lookup_alist_insert {α : Type} : ∀ (xs : List Nat) (ys : List α) (t : spt α) (k : Nat),
    sptree.lookup k (sptree.alist_insert xs ys t) =
      match ALOOKUP (xs.zip ys) k with | some v => some v | none => sptree.lookup k t := by
  intro xs
  induction xs with
  | nil => intro ys t k; simp [sptree.alist_insert, ALOOKUP]
  | cons x xs ih =>
    intro ys t k
    cases ys with
    | nil => simp [sptree.alist_insert, ALOOKUP]
    | cons y ys =>
      simp only [sptree.alist_insert, List.zip_cons_cons, ALOOKUP, Aux.lookup_insert, ih]
      by_cases h : k = x
      · simp [h]
      · simp [h, Ne.symm h]

/-! ### Words -/

theorem n2w_lsr_1 {α : Type} (n : Nat) (h : n < dimword α) :
    (n2w n : word α) >>> 1 = (n2w (n / 2) : word α) := by
  unfold dimword at h
  apply BitVec.eq_of_toNat_eq
  simp only [n2w, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

theorem read_bitmap_4 {α : Type} (ws : List (word α)) (h : misc.good_dimindex α) :
    stackSem.read_bitmap ((4 : word α) :: ws) = some [false, false] := by
  have hd : 32 ≤ dimindex α := by rcases h with h | h <;> omega
  have hn : (4 : word α).toNat = 4 := by
    show 4 % 2 ^ dimindex α = 4
    apply Nat.mod_eq_of_lt
    calc 4 < 2 ^ 32 := by decide
      _ ≤ 2 ^ dimindex α := Nat.pow_le_pow_right (by decide) hd
  have hb (i : Nat) (hi : i < dimindex α) : fcp_index (4 : word α) i ↔ Nat.testBit 4 i = true := by
    unfold fcp_index
    rw [if_pos hi, BitVec.getLsbD, hn]
  have hm : ¬ word_msb (4 : word α) := by
    unfold word_msb
    rw [hb _ (by omega)]
    rcases h with h | h <;> rw [h] <;> decide
  have h0 : (4 : word α) ≠ 0 := by
    intro he
    have := congrArg BitVec.toNat he
    rw [hn] at this
    simp at this
  have hl : stackSem.bit_length (4 : word α) = 3 := by
    unfold stackSem.bit_length
    rw [if_neg h0]
    show Nat.log2 (4 : word α).toNat + 1 = 3
    rw [hn]; decide
  unfold stackSem.read_bitmap
  rw [if_neg hm, hl, Aux.GENLIST_eq]
  have e0 : ¬ fcp_index (4 : word α) 0 := by rw [hb _ (by omega)]; decide
  have e1 : ¬ fcp_index (4 : word α) 1 := by rw [hb _ (by omega)]; decide
  show some [if fcp_index (4 : word α) 0 then true else false,
    if fcp_index (4 : word α) 1 then true else false] = _
  rw [if_neg e0, if_neg e1]

/-! ### Bitmaps -/

theorem filter_bitmap_len {α : Type} : ∀ (bs : List Bool) (xs ts r : List α),
    stackSem.filter_bitmap bs xs = some (ts, r) → bs.length ≤ xs.length ∧ r = xs.drop bs.length := by
  intro bs
  induction bs with
  | nil => intro xs ts r h; simp [stackSem.filter_bitmap] at h; simp [h.2]
  | cons b bs ih =>
    intro xs ts r h
    cases xs with
    | nil => cases b <;> simp [stackSem.filter_bitmap] at h
    | cons x xs =>
      cases b with
      | false =>
        simp only [stackSem.filter_bitmap] at h
        have := ih _ _ _ h
        simpa using this
      | true =>
        simp only [stackSem.filter_bitmap, Option.map_eq_some_iff] at h
        obtain ⟨⟨p, q⟩, h, he⟩ := h
        cases he
        have := ih _ _ _ h
        simpa using this

/-- `filter_bitmap` on a prefix that is exactly as long as the bitmap. -/
theorem filter_bitmap_append {α : Type} : ∀ (bs : List Bool) (xs ts ys : List α),
    bs.length = xs.length → stackSem.filter_bitmap bs xs = some (ts, []) →
      stackSem.filter_bitmap bs (xs ++ ys) = some (ts, ys) := by
  intro bs
  induction bs with
  | nil =>
    intro xs ts ys hl h
    cases xs with
    | nil => simp [stackSem.filter_bitmap] at h ⊢; exact h
    | cons => simp at hl
  | cons b bs ih =>
    intro xs ts ys hl h
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      have hl' : bs.length = xs.length := by simpa using hl
      cases b with
      | false =>
        simp only [stackSem.filter_bitmap, List.cons_append] at h ⊢
        exact ih _ _ _ hl' h
      | true =>
        simp only [stackSem.filter_bitmap, List.cons_append, Option.map_eq_some_iff] at h ⊢
        obtain ⟨⟨p, q⟩, h, he⟩ := h
        cases he
        exact ⟨_, ih _ _ _ hl' h, rfl⟩

theorem filter_bitmap_map {α β : Type} (f : α → β) : ∀ (bs : List Bool) (xs : List α),
    stackSem.filter_bitmap bs (xs.map f) =
      (stackSem.filter_bitmap bs xs).map (fun p => (p.1.map f, p.2.map f)) := by
  intro bs
  induction bs with
  | nil => intro xs; simp [stackSem.filter_bitmap]
  | cons b bs ih =>
    intro xs
    cases xs with
    | nil => cases b <;> simp [stackSem.filter_bitmap]
    | cons x xs =>
      cases b <;> simp only [stackSem.filter_bitmap, List.map_cons, ih]
      cases stackSem.filter_bitmap bs xs <;> simp

theorem map_bitmap_success {α : Type} : ∀ (bs : List Bool) (stack a b ls : List α),
    stackSem.filter_bitmap bs stack = some (a,b) → ls.length = a.length →
      ∃ x, stackSem.map_bitmap bs ls stack = some (x,[],stack.drop bs.length) ∧
        stackSem.filter_bitmap bs x = some (ls,[]) ∧ x.length = bs.length := by
  intro bs
  induction bs with
  | nil =>
    intro stack a b ls h hl
    simp only [stackSem.filter_bitmap, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have : ls = [] := by simpa using hl
    subst this
    exact ⟨[], rfl, rfl, rfl⟩
  | cons b bs ih =>
    intro stack a r ls h hl
    cases stack with
    | nil => cases b <;> simp [stackSem.filter_bitmap] at h
    | cons x xs =>
      cases b with
      | false =>
        simp only [stackSem.filter_bitmap] at h
        obtain ⟨y, h1, h2, h3⟩ := ih _ _ _ _ h hl
        exact ⟨x :: y, by simp [stackSem.map_bitmap, h1], by simpa [stackSem.filter_bitmap] using h2,
          by simp [h3]⟩
      | true =>
        simp only [stackSem.filter_bitmap, Option.map_eq_some_iff] at h
        obtain ⟨⟨p, q⟩, h, he⟩ := h
        cases he
        cases ls with
        | nil => simp at hl
        | cons l ls =>
          obtain ⟨y, h1, h2, h3⟩ := ih _ _ _ ls h (by simpa using hl)
          exact ⟨l :: y, by simp [stackSem.map_bitmap, h1], by simp [stackSem.filter_bitmap, h2],
            by simp [h3]⟩

theorem map_bitmap_F {α : Type} : ∀ (bm : List Bool) (ls stack res ls1 stack1 : List α) (n : Nat),
    bm[n]? = some false → stackSem.map_bitmap bm ls stack = some (res,ls1,stack1) →
      ∃ v, res[n]? = some v ∧ stack[n]? = some v := by
  intro bm
  induction bm with
  | nil => intro ls stack res ls1 stack1 n h; simp at h
  | cons b bm ih =>
    intro ls stack res ls1 stack1 n h h'
    cases stack with
    | nil => cases b <;> cases ls <;> simp [stackSem.map_bitmap] at h'
    | cons r rs =>
      cases b with
      | false =>
        simp only [stackSem.map_bitmap, Option.map_eq_some_iff] at h'
        obtain ⟨⟨p, q, t⟩, h', he⟩ := h'
        cases he
        cases n with
        | zero => exact ⟨r, by simp, by simp⟩
        | succ n =>
          have := ih _ _ _ _ _ n (by simpa using h) h'
          simpa using this
      | true =>
        cases ls with
        | nil => simp [stackSem.map_bitmap] at h'
        | cons l ls =>
          simp only [stackSem.map_bitmap, Option.map_eq_some_iff] at h'
          obtain ⟨⟨p, q, t⟩, h', he⟩ := h'
          cases he
          cases n with
          | zero => simp at h
          | succ n =>
            have := ih _ _ _ _ _ n (by simpa using h) h'
            simpa using this

end Aux.M13PartL
