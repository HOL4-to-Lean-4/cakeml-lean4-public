import CakeML.Aux.M13PartL.Maps

/-! The abstract stack: copies of the auxiliary recursions of `WordToStackProof`, and
`enc_stack` / `dec_stack` on related stacks. -/

open Classical
noncomputable section
namespace Aux.M13PartL
open HOL

/-! ### Copies of the recursions -/

def ixl {α : Type} : List α → Nat → List (Nat × α)
  | [], _ => []
  | x :: xs, n => (n + xs.length, x) :: ixl xs n

def hval {α β γ : Type} : List (Option α × β × List γ) → Nat
  | [] => 1
  | (none, _, frame) :: stack => 1 + frame.length + hval stack
  | (some _, _, frame) :: stack => 4 + frame.length + hval stack

def isH {α : Type} : wordSem.stack_frame α → Bool
  | .StackFrame _ _ _ none => false
  | _ => true

abbrev aframe (α : Type) := Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α)

def absS {α β : Type} (bm : List (word α)) : List (wordSem.stack_frame β) → List (wordSem.word_loc α) →
    List Nat → Option (List (aframe α))
  | [], stack, [] => if stack = [wordSem.Word 0] then some [] else none
  | .StackFrame _ _ _ none :: xs, w :: stack, len :: lens =>
      match stackSem.full_read_bitmap bm w with
      | none => none
      | some bits => if bits.length != len || stack.length < len then none else
          (absS bm xs (stack.drop len) lens).map (fun ys => (none, bits, stack.take len) :: ys)
  | .StackFrame _ _ _ (some _) :: xs, w :: stack, len :: lens =>
      if w != wordSem.Word 1 then none else
      match stack with
      | loc :: hv :: w :: rest =>
        match stackSem.full_read_bitmap bm w with
        | none => none
        | some bits => if bits.length != len || rest.length < len then none else
            (absS bm xs (rest.drop len) lens).map (fun ys => (some (loc, hv), bits, rest.take len) :: ys)
      | _ => none
  | _, _, _ => none

/-- The frame condition of `stack_rel_aux`. -/
def fOK {α : Type} (k : Nat) (n : Option Nat) (l0 l : List (Nat × wordSem.word_loc α)) (bits : List Bool)
    (frame : List (wordSem.word_loc α)) : Prop :=
  (∀ x v, ALOOKUP l0 x = some v ∧ ALOOKUP l x = none →
      x / 2 < k + bits.length ∧ oEL (k + bits.length - (x / 2 + 1)) bits = some false ∧
      ALOOKUP (ixl frame k) (x / 2) = some v) ∧
    stackSem.filter_bitmap bits (ixl frame k) = some (l.map (fun p => (p.1 / 2, p.2)), []) ∧
    n.getD (frame.length + 1) = frame.length + 1

def sra {α : Type} (k len : Nat) : List (wordSem.stack_frame α) → List (aframe α) → Prop
  | [], [] => True
  | .StackFrame n l0 l none :: xs, (none, bits, frame) :: stack =>
      fOK k n l0 l bits frame ∧ sra k len xs stack
  | .StackFrame n l0 l (some (h1, l1, l2)) :: xs, (some (loc, hv), bits, frame) :: stack =>
      (h1 < stack.length ∧ isH (EL (stack.length - (h1 + 1)) xs) = true →
        hv = wordSem.Word (n2w (len - hval (LASTN (h1 + 1) stack)))) ∧
      loc = wordSem.Loc l1 l2 ∧ fOK k n l0 l bits frame ∧ sra k len xs stack
  | _, _ => False

def afe {α β γ δ : Type} (p : α × β × List γ) (q : α × β × List δ) : Prop :=
  p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.length = q.2.2.length

/-! ### index lists -/

theorem ixl_snd {α : Type} (xs : List α) (n : Nat) : (ixl xs n).map Prod.snd = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ixl, ih]

theorem ixl_length {α : Type} (xs : List α) (n : Nat) : (ixl xs n).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ixl, ih]

theorem ixl_fst {α β : Type} (n : Nat) : ∀ (xs : List α) (ys : List β), xs.length = ys.length →
    (ixl xs n).map Prod.fst = (ixl ys n).map Prod.fst
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have h' : xs.length = ys.length := by simpa using h
    simp [ixl, h', ixl_fst n xs ys h']

theorem ixl_lookup {α : Type} (xs : List α) (n m : Nat) (h : m < n + xs.length) :
    ALOOKUP (ixl xs n) m = xs[n + xs.length - (m + 1)]? := by
  induction xs with
  | nil =>
    simp only [ixl, ALOOKUP, List.length_nil]
    simp
  | cons x xs ih =>
    simp only [ixl, ALOOKUP, List.length_cons] at h ⊢
    by_cases he : n + xs.length = m
    · rw [if_pos he, show n + (xs.length + 1) - (m + 1) = 0 by omega]; rfl
    · rw [if_neg he, ih (by omega),
        show n + (xs.length + 1) - (m + 1) = (n + xs.length - (m + 1)) + 1 by omega]
      rfl

/-! ### One frame -/

theorem fOK_filter {α : Type} {k : Nat} {n : Option Nat} {l0 l : List (Nat × wordSem.word_loc α)}
    {bits : List Bool} {frame : List (wordSem.word_loc α)} (h : fOK k n l0 l bits frame) :
    stackSem.filter_bitmap bits frame = some (l.map Prod.snd, []) := by
  have := filter_bitmap_map Prod.snd bits (ixl frame k)
  rw [ixl_snd, h.2.1] at this
  rw [this]
  simp

theorem fOK_filter' {α : Type} {k : Nat} {n : Option Nat} {l0 l : List (Nat × wordSem.word_loc α)}
    {bits : List Bool} {frame : List (wordSem.word_loc α)} (h : fOK k n l0 l bits frame)
    (hb : bits.length = frame.length) (rest : List (wordSem.word_loc α)) :
    stackSem.filter_bitmap bits (frame ++ rest) = some (l.map Prod.snd, rest) :=
  filter_bitmap_append _ _ _ _ hb (fOK_filter h)

theorem map_bitmap_more {α : Type} : ∀ (bs : List Bool) (ls stack a c ls' : List α),
    stackSem.map_bitmap bs ls stack = some (a,[],c) →
      stackSem.map_bitmap bs (ls ++ ls') stack = some (a,ls',c) := by
  intro bs
  induction bs with
  | nil =>
    intro ls stack a c ls' h
    simp only [stackSem.map_bitmap, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | cons b bs ih =>
    intro ls stack a c ls' h
    cases stack with
    | nil => cases b <;> cases ls <;> simp [stackSem.map_bitmap] at h
    | cons r rs =>
      cases b with
      | false =>
        simp only [stackSem.map_bitmap, Option.map_eq_some_iff] at h ⊢
        obtain ⟨⟨p, q, t⟩, h, he⟩ := h
        cases he
        exact ⟨_, ih _ _ _ _ ls' h, rfl⟩
      | true =>
        cases ls with
        | nil => simp [stackSem.map_bitmap] at h
        | cons l ls =>
          simp only [stackSem.map_bitmap, List.cons_append, Option.map_eq_some_iff] at h ⊢
          obtain ⟨⟨p, q, t⟩, h, he⟩ := h
          cases he
          exact ⟨_, ih _ _ _ _ ls' h, rfl⟩

theorem filter_bitmap_some {α β : Type} (f : α → β) (bits : List Bool) (xs : List α) (r : List β)
    (h : stackSem.filter_bitmap bits (xs.map f) = some (r, [])) :
    ∃ q, stackSem.filter_bitmap bits xs = some (q, []) ∧ q.map f = r := by
  rw [filter_bitmap_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨q, t⟩, h, he⟩ := h
  simp only [Prod.mk.injEq, List.map_eq_nil_iff] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨q, h, rfl⟩

theorem fOK_dec {α : Type} {k : Nat} {n : Option Nat} {l0 l : List (Nat × wordSem.word_loc α)}
    {bits : List Bool} {frame : List (wordSem.word_loc α)} (h : fOK k n l0 l bits frame)
    (hb : bits.length = frame.length) (ls : List (wordSem.word_loc α)) (hls : l.length ≤ ls.length) :
    ∃ x, x.length = frame.length ∧
      (∀ rest, stackSem.map_bitmap bits ls (frame ++ rest) = some (x, ls.drop l.length, rest)) ∧
      fOK k n l0 ((l.map Prod.fst).zip (ls.take l.length)) bits x := by
  have hlt : (ls.take l.length).length = l.length := by simp; omega
  obtain ⟨x, h1, h2, h3⟩ := map_bitmap_success bits frame (l.map Prod.snd) [] (ls.take l.length)
    (fOK_filter h) (by simp; omega)
  have hx : x.length = frame.length := h3.trans hb
  have hmap : ∀ rest, stackSem.map_bitmap bits ls (frame ++ rest) = some (x, ls.drop l.length, rest) := by
    intro rest
    obtain ⟨y, g1, g2, g3⟩ := map_bitmap_success bits (frame ++ rest) (l.map Prod.snd) rest
      (ls.take l.length) (fOK_filter' h hb rest) (by simp; omega)
    have hxy : y = x := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < bits.length
      · cases hbi : bits[i] with
        | false =>
          have hbi' : bits[i]? = some false := by rw [List.getElem?_eq_getElem hi, hbi]
          obtain ⟨v, e1, e2⟩ := map_bitmap_F _ _ _ _ _ _ i hbi' g1
          obtain ⟨v', e1', e2'⟩ := map_bitmap_F _ _ _ _ _ _ i hbi' h1
          rw [List.getElem?_append_left (by omega), e2'] at e2
          rw [e1, e1', e2]
        | true =>
          -- both agree with the filtered values
          have key : ∀ (bs : List Bool) (a b r : List (wordSem.word_loc α)) (i : Nat),
              a.length = bs.length → b.length = bs.length → bs[i]? = some true →
              stackSem.filter_bitmap bs a = some (r, []) → stackSem.filter_bitmap bs b = some (r, []) →
              a[i]? = b[i]? := by
            intro bs
            induction bs with
            | nil => intro a b r i _ _ h; simp at h
            | cons c bs ih =>
              intro a b r i ha hb' hi ea eb
              cases a with
              | nil => simp at ha
              | cons a0 a =>
              cases b with
              | nil => simp at hb'
              | cons b0 b =>
              have ha' : a.length = bs.length := by simpa using ha
              have hb'' : b.length = bs.length := by simpa using hb'
              cases c with
              | false =>
                simp only [stackSem.filter_bitmap] at ea eb
                cases i with
                | zero => simp at hi
                | succ i => simpa using ih a b r i ha' hb'' (by simpa using hi) ea eb
              | true =>
                simp only [stackSem.filter_bitmap, Option.map_eq_some_iff] at ea eb
                obtain ⟨⟨p, q⟩, ea, he⟩ := ea
                obtain ⟨⟨p', q'⟩, eb, he'⟩ := eb
                simp only [Prod.mk.injEq] at he he'
                obtain ⟨rfl, rfl⟩ := he
                obtain ⟨he', rfl⟩ := he'
                simp only [List.cons.injEq] at he'
                obtain ⟨rfl, rfl⟩ := he'
                cases i with
                | zero => rfl
                | succ i => simpa using ih a b _ i ha' hb'' (by simpa using hi) ea eb
          exact key bits y x _ i g3 h3 (by rw [List.getElem?_eq_getElem hi, hbi]) g2 h2
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    subst hxy
    have := map_bitmap_more _ _ _ _ _ (ls.drop l.length) g1
    rw [List.take_append_drop] at this
    rw [this, hb, List.drop_left]
  refine ⟨x, hx, hmap, ?_, ?_, ?_⟩
  · intro y v hy
    have hn : ALOOKUP l y = none := by
      rw [Aux.ALOOKUP_none_iff]
      have := (Aux.ALOOKUP_none_iff _ _).1 hy.2
      rwa [List.map_fst_zip (by simp; omega)] at this
    obtain ⟨e1, e2, e3⟩ := h.1 y v ⟨hy.1, hn⟩
    refine ⟨e1, e2, ?_⟩
    rw [ixl_lookup _ _ _ (by omega)] at e3 ⊢
    rw [Aux.oEL_eq] at e2
    obtain ⟨u, g1, g2⟩ := map_bitmap_F _ _ _ _ _ _ _ e2 h1
    rw [hx, ← hb, g1, ← g2, hb, e3]
  · obtain ⟨q, q1, q2⟩ := filter_bitmap_some Prod.snd bits (ixl x k) (ls.take l.length)
      (by rw [ixl_snd]; exact h2)
    rw [q1]
    have q3 : q.map Prod.fst = (l.map (fun p => (p.1 / 2, p.2))).map Prod.fst := by
      have a1 := filter_bitmap_map Prod.fst bits (ixl x k)
      have a2 := filter_bitmap_map Prod.fst bits (ixl frame k)
      rw [ixl_fst k x frame hx, a2, h.2.1, q1] at a1
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at a1
      exact a1.1.symm
    congr 2
    apply Aux.M12PartC.fst_snd_ext
    · rw [q3, List.map_map, List.map_map]
      show l.map ((fun n => n / 2) ∘ Prod.fst) =
        ((l.map Prod.fst).zip (ls.take l.length)).map ((fun n => n / 2) ∘ Prod.fst)
      rw [← List.map_map, ← List.map_map, List.map_fst_zip (by simp; omega)]
    · rw [q2, List.map_map]
      show _ = ((l.map Prod.fst).zip (ls.take l.length)).map Prod.snd
      rw [List.map_snd_zip (by simp; omega)]
  · rw [hx]; exact h.2.2

/-! ### Inversion of `absS` -/

theorem absS_nil {α β : Type} (bm : List (word α)) (st : List (wordSem.word_loc α)) (lens : List Nat)
    (r : List (aframe α)) :
    absS bm ([] : List (wordSem.stack_frame β)) st lens = some r ↔ st = [wordSem.Word 0] ∧ lens = [] ∧ r = [] := by
  cases lens with
  | nil => simp [absS, eq_comm]
  | cons => simp [absS]

theorem absS_none {α β : Type} (bm : List (word α)) (n : Option Nat) (l0 l : List (Nat × wordSem.word_loc β))
    (xs : List (wordSem.stack_frame β)) (st : List (wordSem.word_loc α)) (lens : List Nat)
    (r : List (aframe α)) :
    absS bm (.StackFrame n l0 l none :: xs) st lens = some r ↔
      ∃ w bits frame rest lens' ys, st = w :: (frame ++ rest) ∧ lens = frame.length :: lens' ∧
        stackSem.full_read_bitmap bm w = some bits ∧ bits.length = frame.length ∧
        absS bm xs rest lens' = some ys ∧ r = (none,bits,frame) :: ys := by
  constructor
  · intro h
    cases st with
    | nil => simp [absS] at h
    | cons w st =>
    cases lens with
    | nil => simp [absS] at h
    | cons len lens =>
    simp only [absS] at h
    cases hb : stackSem.full_read_bitmap bm w with
    | none => simp [hb] at h
    | some bits =>
      simp only [hb] at h
      split at h
      · cases h
      · rename_i hc
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Classical.not_not,
          Nat.not_lt] at hc
        rw [Option.map_eq_some_iff] at h
        obtain ⟨ys, h, rfl⟩ := h
        have hl : (st.take len).length = len := by simp; omega
        exact ⟨w, bits, st.take len, st.drop len, lens, ys, by rw [List.take_append_drop], by rw [hl],
          hb, by rw [hl]; exact hc.1, h, rfl⟩
  · rintro ⟨w, bits, frame, rest, lens', ys, rfl, rfl, h1, h2, h3, rfl⟩
    simp only [absS, h1]
    rw [if_neg (by simp [h2])]
    simp [h3]

theorem absS_some {α β : Type} (bm : List (word α)) (n : Option Nat) (l0 l : List (Nat × wordSem.word_loc β))
    (h : Nat × Nat × Nat)
    (xs : List (wordSem.stack_frame β)) (st : List (wordSem.word_loc α)) (lens : List Nat)
    (r : List (aframe α)) :
    absS bm (.StackFrame n l0 l (some h) :: xs) st lens = some r ↔
      ∃ loc hv w bits frame rest lens' ys, st = wordSem.Word 1 :: loc :: hv :: w :: (frame ++ rest) ∧
        lens = frame.length :: lens' ∧
        stackSem.full_read_bitmap bm w = some bits ∧ bits.length = frame.length ∧
        absS bm xs rest lens' = some ys ∧ r = (some (loc,hv),bits,frame) :: ys := by
  constructor
  · intro h
    cases st with
    | nil => simp [absS] at h
    | cons w0 st =>
    cases lens with
    | nil => simp [absS] at h
    | cons len lens =>
    simp only [absS] at h
    split at h
    · cases h
    rename_i hw
    have hw : w0 = wordSem.Word 1 := by simpa using hw
    subst hw
    rcases st with _ | ⟨loc, _ | ⟨hv, _ | ⟨w, st⟩⟩⟩
    · cases h
    · cases h
    · cases h
    dsimp only at h
    cases hb : stackSem.full_read_bitmap bm w with
    | none => simp [hb] at h
    | some bits =>
      simp only [hb] at h
      split at h
      · cases h
      · rename_i hc
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Classical.not_not,
          Nat.not_lt] at hc
        rw [Option.map_eq_some_iff] at h
        obtain ⟨ys, h, rfl⟩ := h
        have hl : (st.take len).length = len := by simp; omega
        exact ⟨loc, hv, w, bits, st.take len, st.drop len, lens, ys, by rw [List.take_append_drop], by rw [hl],
          hb, by rw [hl]; exact hc.1, h, rfl⟩
  · rintro ⟨loc, hv, w, bits, frame, rest, lens', ys, rfl, rfl, h1, h2, h3, rfl⟩
    simp only [absS, h1]
    rw [if_neg (by simp), if_neg (by simp [h2])]
    simp [h3]

/-! ### Lengths and suffixes -/

theorem absS_len {α β : Type} (bm : List (word α)) (w : List (wordSem.stack_frame β)) :
    ∀ (s : List (wordSem.word_loc α)) (l : List Nat) (r : List (aframe α)), absS bm w s l = some r →
      hval r = s.length ∧ w.length = r.length ∧ l.length = r.length := by
  induction w with
  | nil =>
    intro s l r h
    obtain ⟨rfl, rfl, rfl⟩ := (absS_nil _ _ _ _).1 h
    exact ⟨rfl, rfl, rfl⟩
  | cons f w ih =>
    intro s l r h
    obtain ⟨n, l0, e, o⟩ := f
    cases o with
    | none =>
      obtain ⟨w', bits, frame, rest, lens', ys, rfl, rfl, h1, h2, h3, rfl⟩ := (absS_none ..).1 h
      obtain ⟨a, b, c⟩ := ih _ _ _ h3
      simp only [hval, List.length_cons, List.length_append]
      omega
    | some o =>
      obtain ⟨loc, hv, w', bits, frame, rest, lens', ys, rfl, rfl, h1, h2, h3, rfl⟩ := (absS_some ..).1 h
      obtain ⟨a, b, c⟩ := ih _ _ _ h3
      simp only [hval, List.length_cons, List.length_append]
      omega

theorem sra_len {α : Type} (k len : Nat) : ∀ (w : List (wordSem.stack_frame α)) (r : List (aframe α)),
    sra k len w r → w.length = r.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sra] at h
  | _ :: _, [], h => by simp [sra] at h
  | .StackFrame _ _ _ none :: xs, (none, _, _) :: ys, h => by
    simp only [sra] at h
    simp [sra_len k len xs ys h.2]
  | .StackFrame _ _ _ (some (_, _, _)) :: xs, (some (_, _), _, _) :: ys, h => by
    simp only [sra] at h
    simp [sra_len k len xs ys h.2.2.2]
  | .StackFrame _ _ _ (some (_, _, _)) :: xs, (none, _, _) :: ys, h => by simp [sra] at h
  | .StackFrame _ _ _ none :: xs, (some (_, _), _, _) :: ys, h => by simp [sra] at h

theorem sra_tail {α : Type} (k len : Nat) (f : wordSem.stack_frame α) (xs : List (wordSem.stack_frame α))
    (p : aframe α) (ys : List (aframe α)) (h : sra k len (f :: xs) (p :: ys)) : sra k len xs ys := by
  obtain ⟨n, l0, l, o⟩ := f
  obtain ⟨o', bits, frame⟩ := p
  rcases o with _ | ⟨a, b, c⟩ <;> rcases o' with _ | ⟨d, e⟩ <;> simp only [sra] at h
  · exact h.2
  · exact h.2.2.2

theorem sra_lastn {α : Type} (k len n : Nat) (w : List (wordSem.stack_frame α)) :
    ∀ (r : List (aframe α)), sra k len w r → sra k len (LASTN n w) (LASTN n r) := by
  induction w with
  | nil =>
    intro r h
    cases r with
    | nil => rw [lastn_all _ _ (Nat.zero_le _), lastn_all _ _ (Nat.zero_le _)]; exact h
    | cons => simp [sra] at h
  | cons f w ih =>
    intro r h
    have hl := sra_len _ _ _ _ h
    by_cases hn : n ≤ w.length
    · cases r with
      | nil => simp at hl
      | cons p r =>
        have hl' : w.length = r.length := by simpa using hl
        rw [lastn_cons_le _ _ _ hn, lastn_cons_le _ _ _ (by omega)]
        exact ih r (sra_tail _ _ _ _ _ _ h)
    · rw [lastn_all n _ (by simp; omega), lastn_all n _ (by rw [← hl]; simp; omega)]
      exact h

theorem hval_lastn {α β γ : Type} (n : Nat) (r : List (Option α × β × List γ)) :
    hval (LASTN n r) ≤ hval r := by
  induction r with
  | nil => rw [lastn_all _ _ (Nat.zero_le _)]; exact Nat.le_refl _
  | cons p r ih =>
    by_cases hn : n ≤ r.length
    · rw [lastn_cons_le _ _ _ hn]
      refine Nat.le_trans ih ?_
      obtain ⟨o, b, c⟩ := p
      cases o <;> simp only [hval] <;> omega
    · rw [lastn_all n _ (by simp; omega)]
      exact Nat.le_refl _

theorem lastn_app {α : Type} (n : Nat) (p l : List α) (h : n ≤ l.length) : LASTN n (p ++ l) = LASTN n l := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.cons_append, lastn_cons_le _ _ _ (by simp; omega), ih]

theorem absS_drop {α β : Type} (bm : List (word α)) (h : Nat) (w : List (wordSem.stack_frame β)) :
    ∀ (s : List (wordSem.word_loc α)) (l : List Nat) (r : List (aframe α)), absS bm w s l = some r →
      absS bm (LASTN h w) (LASTN (hval (LASTN h r)) s) (LASTN h l) = some (LASTN h r) := by
  induction w with
  | nil =>
    intro s l r he
    obtain ⟨h1, h2, h3⟩ := absS_len _ _ _ _ _ he
    rw [lastn_all h [] (Nat.zero_le _), lastn_all h r (by simp at h2; omega), h1,
      lastn_all _ s (Nat.le_refl _), lastn_all h l (by simp at h2; omega)]
    exact he
  | cons f w ih =>
    intro s l r he
    obtain ⟨h1, h2, h3⟩ := absS_len _ _ _ _ _ he
    by_cases hn : h ≤ w.length
    · have step : ∃ p rest len lens' q ys, s = p ++ rest ∧ l = len :: lens' ∧ r = q :: ys ∧
          absS bm w rest lens' = some ys := by
        obtain ⟨n, l0, e, o⟩ := f
        cases o with
        | none =>
          obtain ⟨w', bits, frame, rest, lens', ys, rfl, rfl, _, _, e3, rfl⟩ := (absS_none ..).1 he
          exact ⟨w' :: frame, rest, _, lens', _, ys, rfl, rfl, rfl, e3⟩
        | some o =>
          obtain ⟨loc, hv, w', bits, frame, rest, lens', ys, rfl, rfl, _, _, e3, rfl⟩ :=
            (absS_some ..).1 he
          exact ⟨wordSem.Word 1 :: loc :: hv :: w' :: frame, rest, _, lens', _, ys, rfl, rfl, rfl, e3⟩
      obtain ⟨p, rest, len, lens', q, ys, rfl, rfl, rfl, h4⟩ := step
      obtain ⟨g1, g2, g3⟩ := absS_len _ _ _ _ _ h4
      rw [lastn_cons_le _ _ _ hn, lastn_cons_le _ q _ (by omega), lastn_cons_le _ len _ (by omega),
        lastn_app _ _ _ (by rw [← g1]; exact hval_lastn _ _)]
      exact ih _ _ _ h4
    · rw [lastn_all h _ (by simp; omega), lastn_all h r (by rw [← h2]; simp; omega), h1,
        lastn_all _ s (Nat.le_refl _), lastn_all h l (by rw [h3, ← h2]; simp; omega)]
      exact he

/-! ### The equations of `stackSem.enc_stack` and `stackSem.dec_stack` -/

theorem enc_fuel {α β : Type} (bm : List (word α)) : ∀ (f1 f2 : Nat) (ws : List (wordSem.word_loc β)),
    ws.length < f1 → ws.length < f2 → stackSem.enc_stack_fuel f1 ws bm = stackSem.enc_stack_fuel f2 ws bm := by
  intro f1
  induction f1 with
  | zero => intro f2 ws h; omega
  | succ f1 ih =>
    intro f2 ws h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      cases ws with
      | nil => simp [stackSem.enc_stack_fuel]
      | cons w ws =>
        cases w with
        | Loc => simp [stackSem.enc_stack_fuel]
        | Word x =>
          simp only [stackSem.enc_stack_fuel]
          split
          · rfl
          · cases stackSem.full_read_bitmap bm (wordSem.Word x) with
            | none => rfl
            | some bs =>
              dsimp only
              cases hf : stackSem.filter_bitmap bs ws with
              | none => rfl
              | some p =>
                obtain ⟨ts, rest⟩ := p
                have := (filter_bitmap_len _ _ _ _ hf).2
                have hl : rest.length ≤ ws.length := by rw [this]; simp
                simp only [List.length_cons] at h1 h2
                dsimp only
                rw [ih f2 rest (by omega) (by omega)]

theorem read_some {α β : Type} {bm : List (word α)} {w : wordSem.word_loc β} {bs : List Bool}
    (h : stackSem.full_read_bitmap bm w = some bs) : ∃ x, w = wordSem.Word x ∧ x ≠ 0 := by
  cases w with
  | Loc => simp [stackSem.full_read_bitmap] at h
  | Word x =>
    refine ⟨x, rfl, ?_⟩
    rintro rfl
    simp [stackSem.full_read_bitmap] at h

theorem enc_cons {α β : Type} (bm : List (word α)) (w : wordSem.word_loc β) (bs : List Bool)
    (ws ts rest : List (wordSem.word_loc β))
    (h : stackSem.full_read_bitmap bm w = some bs) (hf : stackSem.filter_bitmap bs ws = some (ts, rest)) :
    stackSem.enc_stack bm (w :: ws) = (stackSem.enc_stack bm rest).map (fun rs => ts ++ rs) := by
  obtain ⟨x, rfl, hx⟩ := read_some h
  have hl : rest.length ≤ ws.length := by rw [(filter_bitmap_len _ _ _ _ hf).2]; simp
  unfold stackSem.enc_stack
  rw [List.length_cons, stackSem.enc_stack_fuel]
  rw [if_neg hx, h]
  dsimp only
  rw [hf]
  dsimp only
  rw [enc_fuel bm (ws.length + 1) (rest.length + 1) rest (by omega) (by omega)]

theorem enc_end {α β : Type} (bm : List (word α)) :
    stackSem.enc_stack bm [(wordSem.Word 0 : wordSem.word_loc β)] = some [] := by
  unfold stackSem.enc_stack
  rw [List.length_cons, stackSem.enc_stack_fuel]
  simp

theorem map_bitmap_len {α : Type} : ∀ (bs : List Bool) (ls xs a b c : List α),
    stackSem.map_bitmap bs ls xs = some (a, b, c) → c.length ≤ xs.length := by
  intro bs
  induction bs with
  | nil => intro ls xs a b c h; simp [stackSem.map_bitmap] at h; simp [h.2.2]
  | cons b bs ih =>
    intro ls xs a b' c h
    cases xs with
    | nil => cases b <;> cases ls <;> simp [stackSem.map_bitmap] at h
    | cons r rs =>
      cases b with
      | false =>
        simp only [stackSem.map_bitmap, Option.map_eq_some_iff] at h
        obtain ⟨⟨p, q, t⟩, h, he⟩ := h
        cases he
        have := ih _ _ _ _ _ h
        simp; omega
      | true =>
        cases ls with
        | nil => simp [stackSem.map_bitmap] at h
        | cons l ls =>
          simp only [stackSem.map_bitmap, Option.map_eq_some_iff] at h
          obtain ⟨⟨p, q, t⟩, h, he⟩ := h
          cases he
          have := ih _ _ _ _ _ h
          simp; omega

theorem dec_fuel {α β : Type} (bm : List (word α)) : ∀ (f1 f2 : Nat) (ts ws : List (wordSem.word_loc β)),
    ws.length < f1 → ws.length < f2 →
      stackSem.dec_stack_fuel f1 bm ts ws = stackSem.dec_stack_fuel f2 bm ts ws := by
  intro f1
  induction f1 with
  | zero => intro f2 ts ws h; omega
  | succ f1 ih =>
    intro f2 ts ws h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      cases ws with
      | nil => simp [stackSem.dec_stack_fuel]
      | cons w ws =>
        cases w with
        | Loc => simp [stackSem.dec_stack_fuel]
        | Word x =>
          simp only [stackSem.dec_stack_fuel]
          split
          · rfl
          · cases stackSem.full_read_bitmap bm (wordSem.Word x) with
            | none => rfl
            | some bs =>
              dsimp only
              cases hf : stackSem.map_bitmap bs ts ws with
              | none => rfl
              | some p =>
                obtain ⟨hd, ts', rest⟩ := p
                have hl := map_bitmap_len _ _ _ _ _ _ hf
                simp only [List.length_cons] at h1 h2
                dsimp only
                rw [ih f2 ts' rest (by omega) (by omega)]

theorem dec_cons {α β : Type} (bm : List (word α)) (w : wordSem.word_loc β) (bs : List Bool)
    (ts ws hd ts' rest : List (wordSem.word_loc β))
    (h : stackSem.full_read_bitmap bm w = some bs)
    (hf : stackSem.map_bitmap bs ts ws = some (hd, ts', rest)) :
    stackSem.dec_stack bm ts (w :: ws) = (stackSem.dec_stack bm ts' rest).map (fun r => w :: (hd ++ r)) := by
  obtain ⟨x, rfl, hx⟩ := read_some h
  have hl := map_bitmap_len _ _ _ _ _ _ hf
  unfold stackSem.dec_stack
  rw [List.length_cons, stackSem.dec_stack_fuel]
  rw [if_neg hx, h]
  dsimp only
  rw [hf]
  dsimp only
  rw [dec_fuel bm (ws.length + 1) (rest.length + 1) ts' rest (by omega) (by omega)]
  rfl

theorem dec_end {α β : Type} (bm : List (word α)) :
    stackSem.dec_stack bm [] [(wordSem.Word 0 : wordSem.word_loc β)] = some [wordSem.Word 0] := by
  unfold stackSem.dec_stack
  rw [List.length_cons, stackSem.dec_stack_fuel]
  simp

/-- The bitmap of a handler frame. -/
theorem read_handler {α β : Type} (bm : List (word α)) (hg : misc.good_dimindex α) (h1 : 1 ≤ bm.length)
    (h4 : HD bm = (4 : word α)) (hb : 0 < dimindex β) :
    stackSem.full_read_bitmap bm (wordSem.Word 1 : wordSem.word_loc β) = some [false, false] := by
  cases bm with
  | nil => simp at h1
  | cons b bm =>
    have : b = 4 := h4
    subst this
    unfold stackSem.full_read_bitmap
    have hne : (1 : word β) ≠ 0 := by
      intro he
      have := congrArg BitVec.toNat he
      have h2 : (1 : word β).toNat = 1 := by
        show 1 % 2 ^ dimindex β = 1
        exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
      rw [h2] at this
      simp at this
    dsimp only
    rw [if_neg hne]
    have h0 : w2n ((1 : word β) - 1) = 0 := by simp [w2n]
    rw [h0, List.drop_zero]
    exact read_bitmap_4 bm hg

theorem good_pos {α : Type} (hg : misc.good_dimindex α) : 0 < dimindex α := by
  rcases hg with h | h <;> omega

theorem enc_lem {α : Type} (bs : List (word α)) (k len : Nat) (hg : misc.good_dimindex α)
    (h1 : 1 ≤ bs.length) (h4 : HD bs = (4 : word α)) (w : List (wordSem.stack_frame α)) :
    ∀ (s : List (wordSem.word_loc α)) (l : List Nat) (r : List (aframe α)),
      absS bs w s l = some r → sra k len w r → stackSem.enc_stack bs s = some (wordSem.enc_stack w) := by
  induction w with
  | nil =>
    intro s l r h _
    obtain ⟨rfl, rfl, rfl⟩ := (absS_nil _ _ _ _).1 h
    exact enc_end bs
  | cons f w ih =>
    intro s l r h hr
    obtain ⟨n, l0, e, o⟩ := f
    rcases o with _ | ⟨x, l1, l2⟩
    · obtain ⟨w', bits, frame, rest, lens', ys, rfl, rfl, g1, g2, g3, rfl⟩ := (absS_none ..).1 h
      simp only [sra] at hr
      rw [enc_cons bs w' bits _ _ rest g1 (fOK_filter' hr.1 g2 rest), ih _ _ _ g3 hr.2]
      rfl
    · obtain ⟨loc, hv, w', bits, frame, rest, lens', ys, rfl, rfl, g1, g2, g3, rfl⟩ := (absS_some ..).1 h
      simp only [sra] at hr
      rw [enc_cons bs _ _ _ [] (w' :: (frame ++ rest)) (read_handler bs hg h1 h4 (good_pos hg)) rfl,
        enc_cons bs w' bits _ _ rest g1 (fOK_filter' hr.2.2.1 g2 rest), ih _ _ _ g3 hr.2.2.2]
      rfl

theorem afe_hval {α β γ δ : Type} : ∀ (xs : List (Option α × β × List γ)) (ys : List (Option α × β × List δ)),
    LIST_REL afe xs ys → hval xs = hval ys
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | (o, b, c) :: xs, (o', b', c') :: ys, h => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    dsimp only at h1 h2 h3
    subst h1
    cases o <;> simp only [hval, h3, afe_hval xs ys h4]

theorem kS_isH {α : Type} : ∀ (xs ys : List (wordSem.stack_frame α)) (n : Nat),
    Aux.M12PartC.kS xs ys → n < xs.length → isH (EL n xs) = isH (EL n ys)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, h, _ => h.elim
  | .StackFrame _ _ _ o :: xs, .StackFrame _ _ _ o' :: ys, 0, h, _ => by
    have : o = o' := h.1.2.2.2
    subst this
    simp only [EL, HD]
    cases o <;> rfl
  | x :: xs, y :: ys, n + 1, h, hn => kS_isH xs ys n h.2 (by simpa using hn)

theorem dec_lem {α : Type} (bs : List (word α)) (k len : Nat) (hg : misc.good_dimindex α)
    (h1 : 1 ≤ bs.length) (h4 : HD bs = (4 : word α)) (w : List (wordSem.stack_frame α)) :
    ∀ (s : List (wordSem.word_loc α)) (l : List Nat) (r : List (aframe α)) (ls : List (wordSem.word_loc α))
      (wd : List (wordSem.stack_frame α)),
      absS bs w s l = some r → sra k len w r → wordSem.dec_stack ls w = some wd →
        ∃ sd rd, stackSem.dec_stack bs ls s = some sd ∧ absS bs wd sd l = some rd ∧ sra k len wd rd ∧
          LIST_REL afe r rd := by
  induction w with
  | nil =>
    intro s l r ls wd h _ hd
    obtain ⟨rfl, rfl, rfl⟩ := (absS_nil _ _ _ _).1 h
    rw [Aux.M12PartC.dec_nil] at hd
    split at hd
    · rename_i hls
      subst hls
      cases hd
      exact ⟨_, [], dec_end bs, h, trivial, trivial⟩
    · cases hd
  | cons f w ih =>
    intro s l r ls wd h hr hd
    obtain ⟨n, l0, e, o⟩ := f
    rw [Aux.M12PartC.dec_cons] at hd
    split at hd
    · cases hd
    rename_i hle
    rw [Option.map_eq_some_iff] at hd
    obtain ⟨wd', hd, rfl⟩ := hd
    have hk := Aux.M12PartC.dec_kS _ _ _ hd
    rcases o with _ | ⟨x, l1, l2⟩
    · obtain ⟨w', bits, frame, rest, lens', ys, rfl, rfl, g1, g2, g3, rfl⟩ := (absS_none ..).1 h
      simp only [sra] at hr
      obtain ⟨sd, rd, d1, d2, d3, d4⟩ := ih _ _ _ _ _ g3 hr.2 hd
      obtain ⟨x, x1, x2, x3⟩ := fOK_dec hr.1 g2 ls (by omega)
      refine ⟨w' :: (x ++ sd), (none, bits, x) :: rd, ?_, ?_, ?_, ?_, d4⟩
      · rw [dec_cons bs w' bits _ _ _ _ _ g1 (x2 rest), d1]; rfl
      · exact (absS_none ..).2 ⟨w', bits, x, sd, lens', rd, rfl, by rw [x1], g1, by rw [x1]; exact g2, d2, rfl⟩
      · simp only [sra]; exact ⟨x3, d3⟩
      · exact ⟨rfl, rfl, x1.symm⟩
    · obtain ⟨loc, hv, w', bits, frame, rest, lens', ys, rfl, rfl, g1, g2, g3, rfl⟩ := (absS_some ..).1 h
      simp only [sra] at hr
      obtain ⟨hr1, hr2, hr3, hr4⟩ := hr
      obtain ⟨sd, rd, d1, d2, d3, d4⟩ := ih _ _ _ _ _ g3 hr4 hd
      obtain ⟨y, x1, x2, x3⟩ := fOK_dec hr3 g2 ls (by omega)
      refine ⟨wordSem.Word 1 :: loc :: hv :: w' :: (y ++ sd), (some (loc,hv), bits, y) :: rd, ?_, ?_, ?_, ?_, d4⟩
      · rw [dec_cons bs _ _ ls _ [loc,hv] ls (w' :: (frame ++ rest)) (read_handler bs hg h1 h4 (good_pos hg)) rfl,
          dec_cons bs w' bits _ _ _ _ _ g1 (x2 rest), d1]
        rfl
      · exact (absS_some ..).2 ⟨loc, hv, w', bits, y, sd, lens', rd, rfl, by rw [x1], g1,
          by rw [x1]; exact g2, d2, rfl⟩
      · simp only [sra]
        have hl1 := sra_len _ _ _ _ hr4
        have hl2 := Aux.M12PartC.lr_length d4
        refine ⟨?_, hr2, x3, d3⟩
        rintro ⟨i1, i2⟩
        rw [← afe_hval _ _ (Aux.M12PartC.lr_lastn (x+1) d4)]
        apply hr1
        refine ⟨by omega, ?_⟩
        rw [kS_isH _ _ _ hk (by omega), hl2]
        exact i2
      · exact ⟨rfl, rfl, x1.symm⟩

/-! ### Length of a decoded stack, and the locals of a frame -/

theorem map_bitmap_sum {α : Type} : ∀ (bs : List Bool) (ls xs a b c : List α),
    stackSem.map_bitmap bs ls xs = some (a, b, c) → a.length + c.length = xs.length := by
  intro bs
  induction bs with
  | nil => intro ls xs a b c h; simp [stackSem.map_bitmap] at h; simp [h.1, h.2.2]
  | cons b bs ih =>
    intro ls xs a b' c h
    cases xs with
    | nil => cases b <;> cases ls <;> simp [stackSem.map_bitmap] at h
    | cons r rs =>
      cases b with
      | false =>
        simp only [stackSem.map_bitmap, Option.map_eq_some_iff] at h
        obtain ⟨⟨p, q, t⟩, h, he⟩ := h
        cases he
        have := ih _ _ _ _ _ h
        simp; omega
      | true =>
        cases ls with
        | nil => simp [stackSem.map_bitmap] at h
        | cons l ls =>
          simp only [stackSem.map_bitmap, Option.map_eq_some_iff] at h
          obtain ⟨⟨p, q, t⟩, h, he⟩ := h
          cases he
          have := ih _ _ _ _ _ h
          simp; omega

theorem dec_len_fuel {α β : Type} (bm : List (word α)) : ∀ (f : Nat) (ts ws r : List (wordSem.word_loc β)),
    stackSem.dec_stack_fuel f bm ts ws = some r → r.length = ws.length := by
  intro f
  induction f with
  | zero => intro ts ws r h; cases ws <;> simp [stackSem.dec_stack_fuel] at h
  | succ f ih =>
    intro ts ws r h
    cases ws with
    | nil => simp [stackSem.dec_stack_fuel] at h
    | cons w ws =>
      cases w with
      | Loc => simp [stackSem.dec_stack_fuel] at h
      | Word x =>
        simp only [stackSem.dec_stack_fuel] at h
        split at h
        · split at h
          · rename_i hc
            cases h
            simp_all
          · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i hd ts' rest hm
              have h1 := map_bitmap_sum _ _ _ _ _ _ hm
              rw [Option.map_eq_some_iff] at h
              obtain ⟨r', h, rfl⟩ := h
              have := ih _ _ _ h
              simp; omega

theorem dec_len {α β : Type} (bm : List (word α)) (ts ws r : List (wordSem.word_loc β))
    (h : stackSem.dec_stack bm ts ws = some r) : r.length = ws.length := dec_len_fuel bm _ ts ws r h

theorem filter_bitmap_mem {α : Type} : ∀ (bs : List Bool) (xs a b : List α),
    stackSem.filter_bitmap bs xs = some (a, b) → ∀ x ∈ a, x ∈ xs := by
  intro bs
  induction bs with
  | nil =>
    intro xs a b h x hx
    simp only [stackSem.filter_bitmap, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hx
    cases hx
  | cons c bs ih =>
    intro xs a b h x hx
    cases xs with
    | nil => cases c <;> simp [stackSem.filter_bitmap] at h
    | cons y ys =>
      cases c with
      | false =>
        simp only [stackSem.filter_bitmap] at h
        exact List.mem_cons_of_mem _ (ih _ _ _ h x hx)
      | true =>
        simp only [stackSem.filter_bitmap, Option.map_eq_some_iff] at h
        obtain ⟨⟨p, q⟩, h, he⟩ := h
        cases he
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih _ _ _ h x hx)

theorem ixl_mem {α : Type} (n m : Nat) (v : α) : ∀ (xs : List α), (m, v) ∈ ixl xs n →
    n ≤ m ∧ m < n + xs.length ∧ xs[n + xs.length - (m + 1)]? = some v
  | [], h => by simp [ixl] at h
  | x :: xs, h => by
    rw [ixl, List.mem_cons] at h
    rcases h with h | h
    · cases h
      refine ⟨by omega, by simp, ?_⟩
      rw [List.length_cons, show n + (xs.length + 1) - (n + xs.length + 1) = 0 by omega]
      rfl
    · obtain ⟨h1, h2, h3⟩ := ixl_mem n m v xs h
      refine ⟨h1, by simp; omega, ?_⟩
      rw [List.length_cons, show n + (xs.length + 1) - (m + 1) = (n + xs.length - (m + 1)) + 1 by omega]
      exact h3

/-- The locals restored from a frame are in the frame. -/
theorem frame_locals {α : Type} {k : Nat} {n : Option Nat} {l0 l : List (Nat × wordSem.word_loc α)}
    {bits : List Bool} {frame : List (wordSem.word_loc α)} (h : fOK k n l0 l bits frame)
    (hb : bits.length = frame.length)
    (hl : ∀ x ∈ l.map Prod.fst, EVEN x ∧ k ≤ x / 2) (hl0 : ∀ x ∈ l0.map Prod.fst, EVEN x ∧ k ≤ x / 2)
    (i : Nat) (v : wordSem.word_loc α)
    (hv : sptree.lookup i (sptree.union (sptree.fromAList l) (sptree.fromAList l0)) = some v) :
    EVEN i ∧ k ≤ i / 2 ∧ i / 2 < k + frame.length ∧ frame[k + frame.length - (i / 2 + 1)]? = some v := by
  rw [Aux.lookup_union, Aux.lookup_fromAList, Aux.lookup_fromAList] at hv
  cases hc : ALOOKUP l i with
  | none =>
    rw [hc] at hv
    have hv : ALOOKUP l0 i = some v := hv
    obtain ⟨e1, e2, e3⟩ := h.1 i v ⟨hv, hc⟩
    obtain ⟨g1, g2⟩ := hl0 i (List.mem_map.2 ⟨_, Aux.ALOOKUP_some_mem _ _ _ hv, rfl⟩)
    refine ⟨g1, g2, by omega, ?_⟩
    rw [← ixl_lookup _ _ _ (by omega)]
    exact e3
  | some u =>
    rw [hc] at hv
    have hv : u = v := by simpa using hv
    subst hv
    have hm := Aux.ALOOKUP_some_mem _ _ _ hc
    obtain ⟨g1, g2⟩ := hl i (List.mem_map.2 ⟨_, hm, rfl⟩)
    have hm' : (i / 2, u) ∈ l.map (fun p => (p.1 / 2, p.2)) := List.mem_map.2 ⟨_, hm, rfl⟩
    obtain ⟨_, a2, a3⟩ := ixl_mem k _ _ _ (filter_bitmap_mem _ _ _ _ h.2.1 _ hm')
    exact ⟨g1, g2, a2, a3⟩

/-! ### Raising to a handler frame -/

theorem raise_lem {α : Type}
    (n handler k : Nat) (sstack : List (wordSem.word_loc α))
    (wstack : List (wordSem.stack_frame α)) (l l0 : List (Nat × wordSem.word_loc α))
    (m : Option Nat) (h1 l3 l4 : Nat) (rest : List (wordSem.stack_frame α))
    (bs : List (word α)) (lens : List Nat) (stack : List (aframe α))
    (hh : handler + 1 ≤ wstack.length)
    (hs : SORTED (fun x y : Nat × wordSem.word_loc α => x.1 > y.1) l)
    (hw : LASTN (handler + 1) wstack = .StackFrame m l0 l (some (h1,l3,l4)) :: rest)
    (ha : absS bs wstack (sstack.drop n) lens = some stack)
    (hr : sra k sstack.length wstack stack) :
      ∃ (ex : wordSem.word_loc α × wordSem.word_loc α)
        (payload : List Bool × List (wordSem.word_loc α)),
        LASTN (handler + 1) stack = (some ex,payload) :: LASTN handler stack ∧
        3 ≤ sstack.length ∧ 3 ≤ hval (LASTN (handler + 1) stack) ∧
        EL (sstack.length - hval (LASTN (handler + 1) stack) + 1) sstack = wordSem.Loc l3 l4 ∧
        (h1 < rest.length ∧ isH (EL (rest.length - (h1 + 1)) rest) = true →
          EL (sstack.length - hval (LASTN (handler + 1) stack) + 2) sstack =
            wordSem.Word (n2w (sstack.length - hval (LASTN (h1 + 1) (LASTN (handler + 1) stack))))) ∧
        sra k sstack.length
          (.StackFrame m l0
            (Prod.fst (wordSem.env_to_list (sptree.fromAList l) (fun _ n => n))) none :: rest)
          ((none,payload) :: LASTN handler stack) ∧
        absS bs
          (.StackFrame m l0
            (Prod.fst (wordSem.env_to_list (sptree.fromAList l) (fun _ n => n))) none :: rest)
          (sstack.drop (sstack.length - hval (LASTN (handler + 1) stack) + 3))
          (LASTN (handler + 1) lens) = some ((none,payload) :: LASTN handler stack) := by
  have hr' := sra_lastn k sstack.length (handler + 1) _ _ hr
  have ha' := absS_drop bs (handler + 1) _ _ _ _ ha
  obtain ⟨i1, i2, i3⟩ := absS_len _ _ _ _ _ ha
  have hle : hval (LASTN (handler + 1) stack) ≤ (sstack.drop n).length := by
    rw [← i1]; exact hval_lastn _ _
  have hle' : hval (LASTN (handler + 1) stack) ≤ sstack.length := by simp at hle; omega
  have hsuf : LASTN (hval (LASTN (handler + 1) stack)) (sstack.drop n) =
      sstack.drop (sstack.length - hval (LASTN (handler + 1) stack)) := by
    have := lastn_app (hval (LASTN (handler + 1) stack)) (sstack.take n) _ hle
    rw [List.take_append_drop] at this
    rw [← this, lastn_drop]
  rw [hsuf] at ha'
  rw [hw] at ha' hr'
  obtain ⟨loc, hv, w', bits, frame, rest', lens', ys, j1, j2, j3, j4, j5, j6⟩ := (absS_some ..).1 ha'
  have hys : ys = LASTN handler stack := by
    have hl : (LASTN (handler + 1) stack).length = handler + 1 := by rw [lastn_length]; omega
    rw [j6] at hl
    have hl' : ys.length = handler := by simpa using hl
    have e : stack = stack.take (stack.length - (handler + 1)) ++ ((some (loc,hv),bits,frame) :: ys) := by
      rw [← j6, lastn_drop, List.take_append_drop]
    rw [e, show stack.take (stack.length - (handler + 1)) ++ ((some (loc,hv),bits,frame) :: ys) =
      (stack.take (stack.length - (handler + 1)) ++ [(some (loc,hv),bits,frame)]) ++ ys by simp,
      lastn_app _ _ _ (by omega), lastn_all _ _ (by omega)]
  have hget : ∀ i, sstack[sstack.length - hval (LASTN (handler + 1) stack) + i]? =
      (wordSem.Word 1 :: loc :: hv :: w' :: (frame ++ rest'))[i]? := by
    intro i
    rw [← j1, List.getElem?_drop]
  rw [j6] at hr'
  simp only [sra] at hr'
  obtain ⟨r1, r2, r3, r4⟩ := hr'
  have hrl := sra_len _ _ _ _ r4
  have h4 : 4 ≤ hval (LASTN (handler + 1) stack) := by
    rw [j6]; simp only [hval]; omega
  refine ⟨(loc,hv), (bits,frame), by rw [j6, hys], by omega, by omega, ?_, ?_, ?_, ?_⟩
  · apply el_some
    rw [hget, ← r2]; rfl
  · rintro ⟨q1, q2⟩
    apply el_some
    rw [hget]
    have := r1 ⟨by omega, by rw [← hrl]; exact q2⟩
    rw [j6, lastn_cons_le _ _ _ (by omega), ← this]
    rfl
  · rw [e2l_fromAList l hs, ← hys]
    simp only [sra]
    exact ⟨r3, r4⟩
  · rw [e2l_fromAList l hs, ← hys]
    refine (absS_none ..).2 ⟨w', bits, frame, rest', lens', ys, ?_, j2, j3, j4, j5, rfl⟩
    rw [← List.drop_drop, j1]
    rfl

end Aux.M13PartL
