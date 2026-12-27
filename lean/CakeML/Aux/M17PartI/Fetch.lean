import CakeML.Compiler.Backend.Proofs.LabFilterProof

open HOL labLang labSem labProps lab_to_target
open Classical
namespace Aux.M17PartI

theorem sections {motive : List sec → Prop}
    (nil : motive [])
    (empty : ∀ k md rest, motive rest → motive (Section k [] md :: rest))
    (step : ∀ k y ys md rest, motive (Section k ys md :: rest) →
      motive (Section k (y :: ys) md :: rest)) (code : List sec) : motive code := by
  induction code with
  | nil => exact nil
  | cons s rest ih =>
    obtain ⟨k, ls, md⟩ := s
    induction ls with
    | nil => exact empty k md rest ih
    | cons y ys ih' => exact step k y ys md rest ih'

theorem fetch_pair (R : line → line → Prop) (S : List sec → List sec → Prop)
    (label : ∀ x y, R x y → is_Label x = is_Label y)
    (left : ∀ x xs, ¬ S (x :: xs) [])
    (right : ∀ y ys, ¬ S [] (y :: ys))
    (both : ∀ k l md xs k' l' md' ys,
      S (Section k l md :: xs) (Section k' l' md' :: ys) ↔
        S xs ys ∧ LIST_REL R l l' ∧ k = k')
    (pc : Nat) (xs ys : List sec) (h : S xs ys) :
    OPTREL R (asm_fetch_aux pc xs) (asm_fetch_aux pc ys) := by
  induction xs using sections generalizing pc ys with
  | nil =>
    cases ys with
    | nil => simp [asm_fetch_aux, OPTREL]
    | cons y ys => exact (right _ _ h).elim
  | empty k md rest ih =>
    rcases ys with _ | ⟨⟨k', ls, md'⟩, ys⟩
    · exact (left _ _ h).elim
    obtain ⟨hs, hl, _⟩ := (both ..).mp h
    cases ls with
    | nil => simpa only [asm_fetch_aux] using ih pc ys hs
    | cons => simp [LIST_REL] at hl
  | step k x l md rest ih =>
    rcases ys with _ | ⟨⟨k', ls, md'⟩, ys⟩
    · exact (left _ _ h).elim
    obtain ⟨hs, hl, hk⟩ := (both ..).mp h
    cases ls with
    | nil => simp [LIST_REL] at hl
    | cons y r =>
      rw [LIST_REL] at hl
      have ht := (both k l md rest k' r md' ys).mpr ⟨hs, hl.2, hk⟩
      simp only [asm_fetch_aux, label _ _ hl.1]
      split
      · exact ih _ _ ht
      split
      · exact hl.1
      · exact ih _ _ ht

theorem fetch_split (ok : Nat → line → Prop) (allOk : Nat → List sec → Prop)
    (pos : Nat → Nat → List sec → Nat)
    (emptyOk : ∀ n k md xs, allOk n (Section k [] md :: xs) → allOk n xs)
    (stepOk : ∀ n k y ys md xs, allOk n (Section k (y :: ys) md :: xs) →
      ok n y ∧ allOk (n + line_length y) (Section k ys md :: xs))
    (labelOk : ∀ n i j l, ok n (Label i j l) → l = 0)
    (posNil : ∀ i n, pos i n [] = n)
    (posEmpty : ∀ i n k md xs, pos i n (Section k [] md :: xs) = pos i n xs)
    (posStep : ∀ i n k y ys md xs, pos i n (Section k (y :: ys) md :: xs) =
      if is_Label y then pos i (n + line_length y) (Section k ys md :: xs)
      else if i = 0 then n else pos (i - 1) (n + line_length y) (Section k ys md :: xs))
    (pc n : Nat) (xs : List sec) (x : line)
    (ha : allOk n xs) (hf : asm_fetch_aux pc xs = some x) :
    ∃ bs tail, prog_to_bytes xs = (bs ++ line_bytes x) ++ tail ∧
      LENGTH bs + n = pos pc n xs ∧
      LENGTH bs + n + LENGTH (line_bytes x) = pos (pc+1) n xs ∧ ok (pos pc n xs) x := by
  have len : ∀ n y, ok n y → LENGTH (line_bytes y) = line_length y := by
    intro n y h
    cases y with
    | Label i j l => simp [line_bytes, LENGTH, line_length, labelOk _ _ _ _ h]
    | Asm | LabAsm => rfl
  have zero : ∀ code n, allOk n code → pos 0 n code = n := by
    intro code
    induction code using sections with
    | nil => exact fun n _ => posNil 0 n
    | empty k md xs ih =>
      intro n h
      rw [posEmpty]
      exact ih _ (emptyOk _ _ _ _ h)
    | step k y ys md xs ih =>
      intro n h
      obtain ⟨hy, ht⟩ := stepOk _ _ _ _ _ _ h
      rw [posStep, ih _ ht]
      cases y with
      | Label i j l => simp [line_length, labelOk _ _ _ _ hy]
      | Asm | LabAsm => simp [is_Label]
  induction xs using sections generalizing pc n with
  | nil => simp [asm_fetch_aux] at hf
  | empty k md xs ih =>
    rw [asm_fetch_aux] at hf
    rw [prog_to_bytes, posEmpty, posEmpty]
    exact ih _ _ (emptyOk _ _ _ _ ha) hf
  | step k y ys md xs ih =>
    obtain ⟨hy, ht⟩ := stepOk _ _ _ _ _ _ ha
    rw [asm_fetch_aux] at hf
    rw [prog_to_bytes, posStep, posStep]
    have extend (i : Nat) (h : asm_fetch_aux i (Section k ys md :: xs) = some x) :=
      ih i _ ht h
    by_cases hl : is_Label y
    · simp only [hl, if_true] at hf ⊢
      obtain ⟨bs, tail, he, h1, h2, hx⟩ := extend pc hf
      refine ⟨line_bytes y ++ bs, tail, ?_, ?_, ?_, hx⟩
      · simp only [he, List.append_assoc]
      all_goals rw [show LENGTH (line_bytes y ++ bs) = line_length y + LENGTH bs by
        rw [← len _ _ hy]; exact List.length_append]; omega
    · cases pc with
      | zero =>
        simp only [hl, if_false, if_true, Nat.zero_add, Nat.one_ne_zero, Nat.sub_self] at hf ⊢
        cases hf
        refine ⟨[], prog_to_bytes (Section k ys md :: xs), by simp, by simp [LENGTH], ?_, hy⟩
        rw [zero _ _ ht, len _ _ hy]
        simp [LENGTH]
      | succ pc =>
        simp only [hl, if_false, Nat.succ_ne_zero, Nat.add_one_sub_one] at hf ⊢
        obtain ⟨bs, tail, he, h1, h2, hx⟩ := extend pc hf
        refine ⟨line_bytes y ++ bs, tail, ?_, ?_, ?_, hx⟩
        · simp only [he, List.append_assoc]
        all_goals rw [show LENGTH (line_bytes y ++ bs) = line_length y + LENGTH bs by
          rw [← len _ _ hy]; exact List.length_append]; omega

theorem lookup_pos {i j t : Nat} {labs : spt (spt Nat)}
    (h : (match sptree.lookup i labs with
      | none => none
      | some f => sptree.lookup j f) = some t) :
    find_pos (Lab i j) labs = t := by
  cases e : sptree.lookup i labs with
  | none => simp [e] at h
  | some f =>
    simp only [e] at h
    simp [find_pos, misc.lookup_any, e, h]

theorem memory {α : Type} {a : word α} {bs : List word8}
    {m : word α → word8} {d k : word α → Prop}
    (h : misc.bytes_in_mem a bs m d k) : misc.bytes_in_memory a bs m d := by
  induction bs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hd, _, he, ht⟩ := h
    exact ⟨he, hd, ih ht⟩

theorem memory_prefix {α : Type} {a : word α} {bs init step : List word8}
    {m : word α → word8} {d k : word α → Prop}
    (h : misc.bytes_in_mem a bs m d k)
    (enc : if LENGTH step = 0 then bs = init
      else bs = APPEND init (FLAT (REPLICATE ((LENGTH bs - LENGTH init) / LENGTH step) step))) :
    misc.bytes_in_memory a init m d := by
  split at enc
  · rw [← enc]
    exact memory h
  · have take : ∀ (l t : List word8) a, misc.bytes_in_mem a (l ++ t) m d k →
        misc.bytes_in_memory a l m d := by
      intro l t p
      induction l generalizing p with
      | nil => intro; trivial
      | cons x xs ih =>
        rw [List.cons_append, misc.bytes_in_mem]
        exact fun ⟨hd, _, he, ht⟩ => ⟨he, hd, ih _ ht⟩
    rw [enc] at h
    exact take _ _ _ h

theorem read_cons {α : Type} {a : word α} {n : Nat} {xs : List word8}
    {m : word α → wordSem.word_loc α} {dm : word α → Prop} {be : Prop}
    (h : misc.read_bytearray a (n+1) (wordSem.mem_load_byte_aux m dm be) = some xs) :
    ∃ w ys, m (byte_align a) = wordSem.Word w ∧ dm (byte_align a) ∧
      misc.read_bytearray (a+1) n (wordSem.mem_load_byte_aux m dm be) = some ys ∧
      xs = get_byte a w be :: ys := by
  rw [misc.read_bytearray] at h
  cases e : m (byte_align a) with
  | Loc => simp [wordSem.mem_load_byte_aux, e] at h
  | Word w =>
    by_cases hd : dm (byte_align a)
    · have load : wordSem.mem_load_byte_aux m dm be a = some (get_byte a w be) := by
        simp [wordSem.mem_load_byte_aux, e, hd]
      rw [load] at h
      cases ht : misc.read_bytearray (a+1) n (wordSem.mem_load_byte_aux m dm be) with
      | none => simp only [ht, reduceCtorEq] at h
      | some ys =>
        refine ⟨w, ys, rfl, hd, rfl, ?_⟩
        simpa only [ht, Option.some.injEq] using h.symm
    · simp [wordSem.mem_load_byte_aux, e, hd] at h

theorem write_word {α : Type} (p : word α) (bs : List word8)
    (m : word α → wordSem.word_loc α) (dm : word α → Prop) (be : Prop)
    (a v : word α) (h : m a = wordSem.Word v) :
    ∃ w, wordSem.write_bytearray p bs m dm be a = wordSem.Word w := by
  induction bs generalizing p with
  | nil => exact ⟨v, h⟩
  | cons x xs ih =>
    obtain ⟨w, hw⟩ := ih (p+1)
    rw [wordSem.write_bytearray, wordSem.mem_store_byte_aux]
    cases he : wordSem.write_bytearray (p+1) xs m dm be (byte_align p) with
    | Loc => exact ⟨v, h⟩
    | Word z =>
      by_cases hd : dm (byte_align p)
      · simp only [hd, if_true, UPDATE]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨_, hw⟩
      · simp only [hd, if_false]
        exact ⟨_, h⟩

end Aux.M17PartI
