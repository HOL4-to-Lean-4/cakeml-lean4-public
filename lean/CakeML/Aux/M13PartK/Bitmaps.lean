/-
  Helper lemmas for `WordToStackProof`: bit lists as numbers and words, `word_list`,
  `read_bitmap`, `filter_bitmap`, sorted association lists and repeated `sptree.insert`.
-/
import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Backend.Semantics.StackSem
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Aux.M12PartF.Words

open Classical
noncomputable section
namespace Aux.M13PartK
open HOL

/-! ## sptree -/

theorem insert_insert {α : Type} (a b : α) (k : Nat) (t : spt α) :
    sptree.insert k a (sptree.insert k b t) = sptree.insert k a t := by
  rcases _root_.Aux.key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
  cases t <;>
  simp only [_root_.Aux.insert_zero, _root_.Aux.insert_odd, _root_.Aux.insert_even] <;>
  (congr 1; exact insert_insert a b _ _)
termination_by k
decreasing_by all_goals omega

/-! ## single bits and small word identities -/

theorem fcp_index_iff {α : Type} (w : word α) (i : Nat) (h : i < dimindex α) :
    fcp_index w i ↔ w.getLsbD i = true := by
  simp [fcp_index, h]

theorem shift_or_one {α : Type} (n : word α) : (n <<< 1) ||| 1 = (n <<< 1) + 1 := by
  symm
  apply BitVec.add_eq_or_of_and_eq_zero
  ext i hi
  by_cases h : i = 0
  · subst h; simp
  · simp [BitVec.getElem_one, h]

theorem n2w_double {α : Type} (n : Nat) : (n2w (2 * n) : word α) = (n2w n : word α) <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  rw [Nat.mul_comm 2 n]
  simp [Nat.mul_mod]

theorem n2w_double_one {α : Type} (n : Nat) :
    (n2w (2 * n + 1) : word α) = (n2w n : word α) <<< 1 + 1 := by
  rw [← n2w_double]
  exact BitVec.ofNat_add _ _

theorem n2w_toNat_emod {α : Type} (w : Int) :
    (n2w (Int.toNat (w % (Int.ofNat (2 ^ dimindex α)))) : word α) = i2w w := by
  rw [_root_.Aux.M12PartF.i2w_ofInt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hp : (0 : Int) < Int.ofNat (2 ^ dimindex α) := by
    have := Nat.two_pow_pos (dimindex α)
    simp only [Int.ofNat_eq_coe]; omega
  have h1 := Int.emod_nonneg w (Int.ne_of_gt hp)
  have h2 := Int.emod_lt_of_pos w hp
  apply Nat.mod_eq_of_lt
  simp only [Int.ofNat_eq_coe] at *
  omega

theorem n2w_Num_emod {α : Type} (w : Int) :
    (n2w (Num (w % (Int.ofNat (2 ^ dimindex α)))) : word α) = i2w w := by
  rw [← n2w_toNat_emod, _root_.Aux.M12PartF.num_natAbs]
  have hp : (0 : Int) < Int.ofNat (2 ^ dimindex α) := by
    have := Nat.two_pow_pos (dimindex α)
    simp only [Int.ofNat_eq_coe]; omega
  have h1 := Int.emod_nonneg w (Int.ne_of_gt hp)
  congr 1
  omega

/-! ## bit lists as numbers -/

theorem testBit_bits : ∀ (bs : List Bool) (i : Nat),
    (word_to_stack.bits_to_word bs).testBit i = bs[i]?.getD false
  | [], i => by simp [word_to_stack.bits_to_word]
  | true :: bs, 0 => by simp [word_to_stack.bits_to_word, Nat.testBit_zero]
  | false :: bs, 0 => by simp [word_to_stack.bits_to_word, Nat.testBit_zero]
  | true :: bs, i + 1 => by
    rw [word_to_stack.bits_to_word, Nat.testBit_succ,
      show (2 * word_to_stack.bits_to_word bs + 1) / 2 = word_to_stack.bits_to_word bs by omega,
      testBit_bits bs i]
    simp
  | false :: bs, i + 1 => by
    rw [word_to_stack.bits_to_word, Nat.testBit_succ,
      show (2 * word_to_stack.bits_to_word bs) / 2 = word_to_stack.bits_to_word bs by omega,
      testBit_bits bs i]
    simp

theorem bits_lt : ∀ (bs : List Bool), word_to_stack.bits_to_word bs < 2 ^ bs.length
  | [] => by simp [word_to_stack.bits_to_word]
  | true :: bs => by
    have := bits_lt bs
    simp only [word_to_stack.bits_to_word, List.length_cons, Nat.pow_succ]; omega
  | false :: bs => by
    have := bits_lt bs
    simp only [word_to_stack.bits_to_word, List.length_cons, Nat.pow_succ]; omega

theorem bits_ge : ∀ (bs : List Bool), 2 ^ bs.length ≤ word_to_stack.bits_to_word (bs ++ [true])
  | [] => by simp [word_to_stack.bits_to_word]
  | true :: bs => by
    have := bits_ge bs
    simp only [word_to_stack.bits_to_word, List.length_cons, List.cons_append, Nat.pow_succ]; omega
  | false :: bs => by
    have := bits_ge bs
    simp only [word_to_stack.bits_to_word, List.length_cons, List.cons_append, Nat.pow_succ]; omega

theorem bits_foldr : ∀ (bs : List Bool),
    word_to_stack.bits_to_word bs = bs.foldr (fun b acc => 2 * acc + (if b = true then 1 else 0)) 0
  | [] => rfl
  | true :: bs => by simp [word_to_stack.bits_to_word, bits_foldr bs]
  | false :: bs => by simp [word_to_stack.bits_to_word, bits_foldr bs]

theorem v2w_bits {α : Type} (xs : List Bool) :
    (v2w (MAP (fun b => b = true) (REVERSE xs)) : word α) = n2w (word_to_stack.bits_to_word xs) := by
  unfold v2w
  rw [bits_foldr, List.foldl_map, List.foldl_reverse]
  congr 2
  funext b acc
  cases b <;> simp

theorem fcp_bits {α : Type} (bs : List Bool) (i : Nat) (h : i < dimindex α) :
    fcp_index (n2w (word_to_stack.bits_to_word bs) : word α) i ↔ bs[i]?.getD false = true := by
  rw [fcp_index_iff _ _ h, BitVec.getLsbD_ofNat, testBit_bits]
  simp [h]

theorem bit_length_bits {α : Type} (qs : List Bool) (h : qs.length + 1 ≤ dimindex α) :
    stackSem.bit_length (n2w (word_to_stack.bits_to_word (qs ++ [true])) : word α) = qs.length + 1 := by
  have h1 := bits_ge qs
  have h2 := bits_lt (qs ++ [true])
  simp only [List.length_append, List.length_singleton] at h2
  have h3 : 2 ^ (qs.length + 1) ≤ 2 ^ dimindex α := Nat.pow_le_pow_right (by omega) h
  have h0 := Nat.two_pow_pos qs.length
  have ht : (n2w (word_to_stack.bits_to_word (qs ++ [true])) : word α).toNat =
      word_to_stack.bits_to_word (qs ++ [true]) := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold stackSem.bit_length
  have hne : (n2w (word_to_stack.bits_to_word (qs ++ [true])) : word α) ≠ 0 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [ht] at this
    simp at this
    omega
  rw [if_neg hne]
  show Nat.log2 (BitVec.toNat _) + 1 = _
  rw [ht, (Nat.log2_eq_iff (by omega)).2 ⟨h1, h2⟩]

theorem genlist_bits {α : Type} (xs ys : List Bool) (h : xs.length ≤ dimindex α) :
    GENLIST (fun i => if fcp_index (n2w (word_to_stack.bits_to_word (xs ++ ys)) : word α) i
      then true else false) xs.length = xs := by
  rw [_root_.Aux.GENLIST_eq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < dimindex α := by omega
    simp only [List.getElem_map, List.getElem_range]
    have he := fcp_bits (α := α) (xs ++ ys) i hi
    rw [List.getElem?_append_left h2, List.getElem?_eq_getElem h2, Option.getD_some] at he
    by_cases hx : xs[i] = true
    · rw [if_pos (he.2 hx), hx]
    · rw [if_neg (fun h => hx (he.1 h))]
      simpa using hx

/-! ## word_list -/

theorem go_fuel (d : Nat) : ∀ (f1 f2 : Nat) (ys : List Bool), ys.length < f1 → ys.length < f2 →
    word_to_stack.word_list.go d f1 ys = word_to_stack.word_list.go d f2 ys := by
  intro f1
  induction f1 with
  | zero => intro f2 ys h; omega
  | succ f1 ih =>
    intro f2 ys h1 h2
    obtain ⟨f2, rfl⟩ : ∃ m, f2 = m + 1 := ⟨f2 - 1, by omega⟩
    rw [word_to_stack.word_list.go, word_to_stack.word_list.go.eq_def d (f2 + 1)]
    by_cases hc : ys.length ≤ d ∨ d = 0
    · simp [hc]
    · simp only [hc, if_false, Nat.add_one_ne_zero, Nat.add_sub_cancel]
      rw [ih f2 (ys.drop d) (by simp; omega) (by simp; omega)]

theorem word_list_eq (xs : List Bool) (d : Nat) :
    word_to_stack.word_list xs d =
      if xs.length ≤ d ∨ d = 0 then [word_to_stack.bits_to_word xs]
      else word_to_stack.bits_to_word (xs.take d ++ [true]) :: word_to_stack.word_list (xs.drop d) d := by
  unfold word_to_stack.word_list
  rw [word_to_stack.word_list.go]
  by_cases hc : xs.length ≤ d ∨ d = 0
  · simp [hc]
  · simp only [hc, if_false, Nat.add_one_ne_zero, Nat.add_sub_cancel]
    rw [go_fuel d xs.length ((xs.drop d).length + 1) (xs.drop d) (by simp; omega) (by omega)]

theorem length_word_list (d : Nat) (hd : 0 < d) : ∀ (n : Nat) (xs : List Bool), xs.length ≤ n →
    (word_to_stack.word_list xs d).length = (xs.length - 1) / d + 1 := by
  intro n
  induction n with
  | zero =>
    intro xs h
    rw [word_list_eq, if_pos (Or.inl (by omega))]
    simp [show xs.length = 0 by omega]
  | succ n ih =>
    intro xs h
    rw [word_list_eq]
    by_cases hc : xs.length ≤ d
    · rw [if_pos (Or.inl hc), Nat.div_eq_of_lt (by omega)]; rfl
    · rw [if_neg (by omega), List.length_cons, ih _ (by simp; omega), List.length_drop,
        show xs.length - 1 = (xs.length - d - 1) + d by omega, Nat.add_div_right _ hd]

theorem n2w_bits_ne_zero {α : Type} (qs : List Bool) (h : qs.length + 1 ≤ dimindex α) :
    (n2w (word_to_stack.bits_to_word (qs ++ [true])) : word α) ≠ 0 := by
  intro e
  have := bit_length_bits qs h
  rw [e] at this
  simp [stackSem.bit_length] at this

/-- The first word of a terminated bitmap is not zero. -/
theorem word_list_head {α : Type} (h2 : 2 ≤ dimindex α) (qs : List Bool) :
    ∃ (w : word α) (ws : List (word α)),
      MAP (n2w (α := α)) (word_to_stack.word_list (qs ++ [true]) (dimindex α - 1)) = w :: ws ∧ w ≠ 0 := by
  rw [word_list_eq]
  by_cases hc : (qs ++ [true]).length ≤ dimindex α - 1
  · rw [if_pos (Or.inl hc)]
    simp only [List.length_append, List.length_singleton] at hc
    exact ⟨_, _, rfl, n2w_bits_ne_zero qs (by omega)⟩
  · rw [if_neg (by omega)]
    exact ⟨_, _, rfl, n2w_bits_ne_zero _ (by simp; omega)⟩

/-! ## read_bitmap -/

theorem read_bitmap_word_list {α : Type} (h2 : 2 ≤ dimindex α) (rest : List (word α)) :
    ∀ (n : Nat) (qs : List Bool), qs.length ≤ n →
      stackSem.read_bitmap (MAP (n2w (α := α)) (word_to_stack.word_list (qs ++ [true]) (dimindex α - 1)) ++ rest)
        = some qs := by
  intro n
  induction n with
  | zero =>
    intro qs h
    have : qs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [word_list_eq, if_pos (Or.inl (by simp; omega))]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, stackSem.read_bitmap]
    have hm : ¬ word_msb (n2w (word_to_stack.bits_to_word [true]) : word α) := by
      unfold word_msb
      rw [fcp_bits _ _ (by omega), List.getElem?_eq_none (by simp; omega)]
      simp
    rw [if_neg hm]
    have := bit_length_bits (α := α) [] (by simp; omega)
    simp only [List.nil_append] at this
    rw [this]
    rfl
  | succ n ih =>
    intro qs h
    rw [word_list_eq]
    by_cases hc : (qs ++ [true]).length ≤ dimindex α - 1
    · rw [if_pos (Or.inl hc)]
      simp only [List.length_append, List.length_singleton] at hc
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, stackSem.read_bitmap]
      have hm : ¬ word_msb (n2w (word_to_stack.bits_to_word (qs ++ [true])) : word α) := by
        unfold word_msb
        rw [fcp_bits _ _ (by omega), List.getElem?_eq_none (by simp; omega)]
        simp
      rw [if_neg hm, bit_length_bits qs (by omega), Nat.add_sub_cancel, genlist_bits qs [true] (by omega)]
    · rw [if_neg (by omega)]
      simp only [List.length_append, List.length_singleton] at hc
      have hd : dimindex α - 1 ≤ qs.length := by omega
      rw [List.take_append_of_le_length hd, List.drop_append_of_le_length hd]
      simp only [List.map_cons, List.cons_append, stackSem.read_bitmap]
      have hl : (qs.take (dimindex α - 1)).length = dimindex α - 1 := by simp; omega
      have hm : word_msb (n2w (word_to_stack.bits_to_word (qs.take (dimindex α - 1) ++ [true])) : word α) := by
        unfold word_msb
        rw [fcp_bits _ _ (by omega), List.getElem?_append_right (by omega), hl]
        simp
      rw [if_pos hm]
      have hih := ih (qs.drop (dimindex α - 1)) (by simp; omega)
      simp only [MAP] at hih
      rw [hih]
      have hg := genlist_bits (α := α) (qs.take (dimindex α - 1)) [true] (by omega)
      rw [hl] at hg
      rw [hg]
      simp

theorem read_bitmap_append {α : Type} : ∀ (l1 l2 : List (word α)) (bits : List Bool),
    stackSem.read_bitmap l1 = some bits → stackSem.read_bitmap (l1 ++ l2) = some bits
  | [], _, _, h => by simp [stackSem.read_bitmap] at h
  | w :: ws, l2, bits, h => by
    simp only [List.cons_append, stackSem.read_bitmap] at h ⊢
    by_cases hm : word_msb w
    · simp only [hm, if_true, Option.map_eq_some_iff] at h ⊢
      obtain ⟨a, ha, hb⟩ := h
      exact ⟨a, read_bitmap_append ws l2 a ha, hb⟩
    · simp only [hm, if_false] at h ⊢
      exact h

theorem append_aux_eq {α : Type} : ∀ (l : misc.app_list α) (xs : List α),
    misc.append_aux l xs = misc.append l ++ xs
  | .Nil, xs => by simp [misc.append, misc.append_aux]
  | .List ys, xs => by simp [misc.append, misc.append_aux]
  | .Append a b, xs => by
    simp only [misc.append, misc.append_aux]
    rw [append_aux_eq a, append_aux_eq b, append_aux_eq a (misc.append_aux b []), append_aux_eq b []]
    simp

theorem append_snoc_list {α : Type} (l : misc.app_list α) (ws : List α) :
    misc.append (.Append l (.List ws)) = misc.append l ++ ws := by
  show misc.append_aux l (misc.append_aux (.List ws) []) = _
  rw [append_aux_eq]
  simp [misc.append_aux]

/-! ## filter_bitmap -/

theorem filter_split {α : Type} : ∀ (bs : List Bool) (ls xs ys : List α),
    stackSem.filter_bitmap bs ls = some (xs, ys) ↔
      bs.length ≤ ls.length ∧ stackSem.filter_bitmap bs (ls.take bs.length) = some (xs, []) ∧
        ys = ls.drop bs.length
  | [], ls, xs, ys => by simp [stackSem.filter_bitmap, eq_comm]
  | b :: bs, [], xs, ys => by cases b <;> simp [stackSem.filter_bitmap]
  | false :: bs, l :: ls, xs, ys => by
    simp only [stackSem.filter_bitmap, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
    rw [filter_split bs ls xs ys]
    simp
  | true :: bs, l :: ls, xs, ys => by
    simp only [stackSem.filter_bitmap, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
      Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, h, rfl, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (filter_split bs ls a b).1 h
      exact ⟨by omega, ⟨a, [], h2, rfl, rfl⟩, h3⟩
    · rintro ⟨h1, ⟨a, b, h2, rfl, rfl⟩, rfl⟩
      exact ⟨a, _, (filter_split bs ls a _).2 ⟨by omega, h2, rfl⟩, rfl, rfl⟩

theorem filter_length {α : Type} : ∀ (bs : List Bool) (ls xs ys : List α),
    stackSem.filter_bitmap bs ls = some (xs, ys) → xs.length ≤ bs.length
  | [], ls, xs, ys, h => by simp [stackSem.filter_bitmap] at h; simp [← h.1]
  | b :: bs, [], xs, ys, h => by cases b <;> simp [stackSem.filter_bitmap] at h
  | false :: bs, l :: ls, xs, ys, h => by
    have := filter_length bs ls xs ys h
    simp; omega
  | true :: bs, l :: ls, xs, ys, h => by
    simp only [stackSem.filter_bitmap, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨a, b, h, rfl, rfl⟩ := h
    have := filter_length bs ls a b h
    simp; omega

theorem filter_mem {α : Type} : ∀ (bs : List Bool) (ls xs ys : List α) (x : α),
    stackSem.filter_bitmap bs ls = some (xs, ys) → x ∈ xs → x ∈ ls
  | [], ls, xs, ys, x, h, hx => by
    simp [stackSem.filter_bitmap] at h
    rw [h.1] at hx
    simp at hx
  | b :: bs, [], xs, ys, x, h, _ => by cases b <;> simp [stackSem.filter_bitmap] at h
  | false :: bs, l :: ls, xs, ys, x, h, hx =>
    List.mem_cons_of_mem _ (filter_mem bs ls xs ys x h hx)
  | true :: bs, l :: ls, xs, ys, x, h, hx => by
    simp only [stackSem.filter_bitmap, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨a, b, h, rfl, rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · exact List.mem_cons_of_mem _ (filter_mem bs ls a b x h hx)

theorem filter_map {α β : Type} (f : α → β) : ∀ (bs : List Bool) (ls : List α),
    stackSem.filter_bitmap bs (ls.map f) =
      (stackSem.filter_bitmap bs ls).map (fun p => (p.1.map f, p.2.map f))
  | [], ls => by simp [stackSem.filter_bitmap]
  | b :: bs, [] => by cases b <;> simp [stackSem.filter_bitmap]
  | false :: bs, l :: ls => by
    simp only [List.map_cons, stackSem.filter_bitmap]
    exact filter_map f bs ls
  | true :: bs, l :: ls => by
    simp only [List.map_cons, stackSem.filter_bitmap]
    rw [filter_map f bs ls]
    cases stackSem.filter_bitmap bs ls <;> simp

theorem filter_zip {α : Type} : ∀ (xs : List Bool) (ys : List α), xs.length = ys.length →
    stackSem.filter_bitmap xs ys =
      some (MAP Prod.fst (FILTER (fun p : α × Bool => p.2 = true) (ZIP (ys, xs))), [])
  | [], [], _ => by simp [stackSem.filter_bitmap, ZIP, FILTER]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | false :: xs, y :: ys, h => by
    rw [stackSem.filter_bitmap, filter_zip xs ys (by simpa using h)]
    simp [ZIP, FILTER]
  | true :: xs, y :: ys, h => by
    rw [stackSem.filter_bitmap, filter_zip xs ys (by simpa using h)]
    simp [ZIP, FILTER]

theorem pair_list_ext {α β : Type} : ∀ (l m : List (α × β)),
    l.map Prod.fst = m.map Prod.fst → l.map Prod.snd = m.map Prod.snd → l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (a, b) :: l, (c, d) :: m, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    rw [pair_list_ext l m h1 h2]

/-! ## sorted association lists -/

theorem sorted_cons {α : Type} : ∀ (xs : List (Nat × α)) (x : Nat × α),
    SORTED (fun x y : Nat × α => x.1 > y.1) (x :: xs) →
      SORTED (fun x y : Nat × α => x.1 > y.1) xs ∧ ∀ y ∈ xs, x.1 > y.1
  | [], x, _ => ⟨trivial, by simp⟩
  | z :: xs, x, h => by
    obtain ⟨h1, h2⟩ := h
    have ih := sorted_cons xs z h2
    refine ⟨h2, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1
    · exact Nat.lt_trans (ih.2 y hy) h1

theorem sorted_ext {α : Type} : ∀ (xs ys : List (Nat × α)),
    SORTED (fun x y : Nat × α => x.1 > y.1) xs → SORTED (fun x y : Nat × α => x.1 > y.1) ys →
      (∀ x, x ∈ ys ↔ x ∈ xs) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by have := (h y).1 (by simp); simp at this
  | x :: xs, [], _, _, h => by have := (h x).2 (by simp); simp at this
  | x :: xs, y :: ys, hx, hy, h => by
    obtain ⟨sx, bx⟩ := sorted_cons xs x hx
    obtain ⟨sy, by'⟩ := sorted_cons ys y hy
    have hxy : x = y := by
      rcases List.mem_cons.1 ((h x).2 (by simp)) with e | e
      · exact e
      · rcases List.mem_cons.1 ((h y).1 (by simp)) with e' | e'
        · exact e'.symm
        · have a := by' x e
          have b := bx y e'
          omega
    subst hxy
    rw [sorted_ext xs ys sx sy]
    intro z
    constructor
    · intro hz
      rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem _ hz)) with rfl | e
      · exact absurd (by' z hz) (Nat.lt_irrefl _)
      · exact e
    · intro hz
      rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem _ hz)) with rfl | e
      · exact absurd (bx z hz) (Nat.lt_irrefl _)
      · exact e

theorem word_le_trans {α : Type} (a b c : word α) (h1 : word_le a b) (h2 : word_le b c) :
    word_le a c := by
  unfold word_le at *
  by_cases ha : word_msb a <;> by_cases hb : word_msb b <;> by_cases hc : word_msb c <;>
    simp [ha, hb, hc] at h1 h2 ⊢ <;> first | exact Nat.le_trans h1 h2 | skip

theorem key_val_trans {α : Type} : transitive (@wordSem.key_val_compare α) := by
  rintro ⟨x, u⟩ ⟨y, v⟩ ⟨z, w⟩ h1 h2
  simp only [wordSem.key_val_compare] at h1 h2 ⊢
  rcases h1 with h1 | ⟨rfl, h1⟩
  · rcases h2 with h2 | ⟨rfl, h2⟩
    · left; omega
    · left; exact h1
  · rcases h2 with h2 | ⟨rfl, h2⟩
    · left; exact h2
    · right
      refine ⟨rfl, ?_⟩
      cases u <;> cases v <;> cases w <;> simp only at h1 h2 ⊢
      · exact word_le_trans _ _ _ h1 h2
      · omega

end Aux.M13PartK
end
